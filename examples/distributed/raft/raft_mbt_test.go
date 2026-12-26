package raft

import (
	"context"
	"errors"
	"fmt"
	"reflect"
	"slices"
	"testing"
	"testing/synctest"
	"time"

	"github.com/hashicorp/raft"
	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/mbt"
)

type entry struct{ Term, Cmd int }

type voteCall struct {
	From, To, Term, LastIndex, LastTerm int
	Live, Answered                      bool
	ReplyTerm                           int
	Granted                             bool
}

type appendCall struct {
	From, To, Term, Prev, PrevTerm int
	Entries                        []entry
	Commit                         int
	Live, Answered                 bool
	ReplyTerm                      int
	Success                        bool
	LastLog                        int
}

// raftState is what the model and raft must agree on after every step.
type raftState struct {
	Role      map[int]string
	Term      map[int]int
	VotedTerm map[int]int // on disk
	VotedFor  map[int]int // on disk
	Leader    map[int]int
	Log       map[int][]entry // on disk
	Commit    map[int]int
	Applied   map[int][]int // what the application was given
}

type key struct {
	vote           bool
	from, to, term int
}

// raftDriver runs three raft servers and moves their messages by hand.
type raftDriver struct {
	mbt.Dispatcher
	net     *network
	servers map[int]*server
	moving  map[key]*request // requests that the model knows about
	command int
}

func (d *raftDriver) Reset(ctx context.Context) error {
	d.net, d.servers, d.moving = &network{}, map[int]*server{}, map[key]*request{}
	var peers raft.Configuration
	for id := 1; id <= 3; id++ {
		peers.Servers = append(peers.Servers, raft.Server{ID: config(id).LocalID, Address: address(id)})
	}
	for id := 1; id <= 3; id++ {
		s := &server{id: id, disk: raft.NewInmemStore()}
		d.servers[id] = s
		boot := &transport{id: id, net: d.net}
		if err := raft.BootstrapCluster(config(id), s.disk, s.disk, raft.NewDiscardSnapshotStore(), boot, peers); err != nil {
			return err
		}
		if err := s.start(d.net); err != nil {
			return err
		}
	}
	type onServer struct{ Server int }
	type onVote struct{ Call voteCall }
	type onAppend struct{ Call appendCall }
	d.Dispatcher = mbt.Actions(
		mbt.Bind("timeoutNow", func(ctx context.Context, in onServer) error { return d.timeoutNow(in.Server) }),
		mbt.Bind("restart", func(ctx context.Context, in onServer) error { return d.restart(in.Server) }),
		mbt.Bind("propose", func(ctx context.Context, in onServer) error {
			d.command++
			d.servers[in.Server].raft.Apply(fmt.Append(nil, d.command), 0)
			return nil
		}),
		mbt.Bind("sendAppend", func(ctx context.Context, in struct{ From, Peer int }) error {
			return d.sendAppend(in.From, in.Peer)
		}),
		mbt.Bind("receiveVote", func(ctx context.Context, in onVote) error {
			return d.receive(key{true, in.Call.From, in.Call.To, in.Call.Term}, in.Call)
		}),
		mbt.Bind("receiveVoteReply", func(ctx context.Context, in onVote) error {
			return d.receiveReply(key{true, in.Call.From, in.Call.To, in.Call.Term}, in.Call)
		}),
		mbt.Bind("receiveAppend", func(ctx context.Context, in onAppend) error {
			return d.receive(key{false, in.Call.From, in.Call.To, in.Call.Term}, in.Call)
		}),
		mbt.Bind("receiveAppendReply", func(ctx context.Context, in onAppend) error {
			return d.receiveReply(key{false, in.Call.From, in.Call.To, in.Call.Term}, in.Call)
		}),
		mbt.Bind("loseAppend", func(ctx context.Context, in onAppend) error {
			k := key{false, in.Call.From, in.Call.To, in.Call.Term}
			d.moving[k].done <- errLost
			delete(d.moving, k)
			return nil
		}),
	)
	return nil
}

func (d *raftDriver) timeoutNow(id int) error {
	header := raft.RPCHeader{ProtocolVersion: raft.ProtocolVersionMax}
	if _, err := d.servers[id].handle(&raft.TimeoutNowRequest{RPCHeader: header}); err != nil {
		return err
	}
	synctest.Wait()
	asked := d.net.take(func(r *request) bool {
		_, vote := r.command.(*raft.RequestVoteRequest)
		return vote && r.from == id
	})
	if len(asked) != 2 {
		return fmt.Errorf("server %d asked %d peers for votes, want 2", id, len(asked))
	}
	for _, r := range asked {
		d.moving[key{true, r.from, r.to, r.term()}] = r
	}
	return nil
}

func (d *raftDriver) restart(id int) error {
	s := d.servers[id]
	if err := s.stop(); err != nil {
		return err
	}
	d.net.take(func(r *request) bool { return r.from == id })
	for k, r := range d.moving {
		if r.from == id {
			r.abandoned = true
			if r.answer != nil {
				delete(d.moving, k)
			}
		}
	}
	return s.start(d.net)
}

// sendAppend takes the next request that the leader offers to a peer. The
// one it offers already can be older than its log, so that one is lost first.
func (d *raftDriver) sendAppend(from, to int) error {
	term := int(d.servers[from].raft.CurrentTerm())
	offered := func() []*request {
		synctest.Wait()
		return d.net.take(func(r *request) bool {
			_, vote := r.command.(*raft.RequestVoteRequest)
			return !vote && r.from == from && r.to == to && r.term() == term
		})
	}
	for _, r := range offered() {
		r.done <- errLost
	}
	// raft waits longer after each lost request. The clock is virtual.
	for wait := time.Millisecond; wait < time.Hour; wait *= 2 {
		if next := offered(); len(next) > 0 {
			d.moving[key{false, from, to, term}] = next[0]
			return nil
		}
		time.Sleep(wait)
	}
	return fmt.Errorf("leader %d offers no request to %d", from, to)
}

// receive gives a request to its receiver, after comparing what raft sent
// with what the model sent.
func (d *raftDriver) receive(k key, want any) error {
	r := d.moving[k]
	if r == nil {
		return fmt.Errorf("raft sent no request %+v", k)
	}
	if err := same(r, want); err != nil {
		return err
	}
	answer, err := d.servers[k.to].handle(r.command)
	if err != nil {
		return err
	}
	r.answer = answer
	if r.abandoned {
		delete(d.moving, k)
	}
	return nil
}

func (d *raftDriver) receiveReply(k key, want any) error {
	r := d.moving[k]
	if err := same(r, want); err != nil {
		return err
	}
	switch reply := r.reply.(type) {
	case *raft.RequestVoteResponse:
		*reply = *r.answer.(*raft.RequestVoteResponse)
	case *raft.AppendEntriesResponse:
		*reply = *r.answer.(*raft.AppendEntriesResponse)
	}
	r.done <- nil
	delete(d.moving, k)
	return nil
}

// same reports a request or answer that differs from the model's.
func same(r *request, want any) error {
	var got any
	switch c := r.command.(type) {
	case *raft.RequestVoteRequest:
		v := voteCall{
			From: r.from, To: r.to, Term: int(c.Term), LastIndex: int(c.LastLogIndex), LastTerm: int(c.LastLogTerm),
			Live: !r.abandoned, Answered: r.answer != nil,
		}
		if a, ok := r.answer.(*raft.RequestVoteResponse); ok {
			v.ReplyTerm, v.Granted = int(a.Term), a.Granted
		}
		got = v
	case *raft.AppendEntriesRequest:
		v := appendCall{
			From: r.from, To: r.to, Term: int(c.Term), Prev: int(c.PrevLogEntry), PrevTerm: int(c.PrevLogTerm),
			Entries: []entry{}, Commit: int(c.LeaderCommitIndex), Live: !r.abandoned, Answered: r.answer != nil,
		}
		for _, l := range c.Entries {
			v.Entries = append(v.Entries, readEntry(l))
		}
		if a, ok := r.answer.(*raft.AppendEntriesResponse); ok {
			v.ReplyTerm, v.Success, v.LastLog = int(a.Term), a.Success, int(a.LastLog)
		}
		got = v
	}
	if w, ok := want.(appendCall); ok && len(w.Entries) == 0 {
		w.Entries = []entry{}
		want = w
	}
	if !reflect.DeepEqual(got, want) {
		return fmt.Errorf("a message differs\n  raft:  %+v\n  model: %+v", got, want)
	}
	return nil
}

func readEntry(l *raft.Log) entry {
	switch l.Type {
	case raft.LogConfiguration:
		return entry{int(l.Term), -1}
	case raft.LogNoop:
		return entry{int(l.Term), 0}
	}
	return entry{int(l.Term), number(l.Data)}
}

func (d *raftDriver) Snapshot(ctx context.Context) (raftState, error) {
	got := raftState{
		Role: map[int]string{}, Term: map[int]int{}, VotedTerm: map[int]int{}, VotedFor: map[int]int{},
		Leader: map[int]int{}, Log: map[int][]entry{}, Commit: map[int]int{}, Applied: map[int][]int{},
	}
	for id, s := range d.servers {
		_, leader := s.raft.LeaderWithID()
		got.Role[id], got.Term[id], got.Leader[id] = s.raft.State().String(), int(s.raft.CurrentTerm()), number(leader)
		got.Commit[id] = int(s.raft.CommitIndex())
		// The stable store answers "not found" before the first vote.
		votedTerm, _ := s.disk.GetUint64([]byte("LastVoteTerm"))
		votedFor, _ := s.disk.Get([]byte("LastVoteCand"))
		got.VotedTerm[id], got.VotedFor[id] = int(votedTerm), number(votedFor)
		s.fsm.mu.Lock()
		got.Applied[id] = append([]int{}, s.fsm.commands...)
		s.fsm.mu.Unlock()
		last, err := s.disk.LastIndex()
		if err != nil {
			return got, err
		}
		for i := uint64(1); i <= last; i++ {
			l, err := s.entry(i)
			if err != nil {
				return got, err
			}
			got.Log[id] = append(got.Log[id], readEntry(&l))
		}
	}
	return got, nil
}

func (d *raftDriver) Close() error {
	var errs []error
	for _, s := range d.servers {
		errs = append(errs, s.stop())
	}
	return errors.Join(errs...)
}

// read returns a variable of the model, by server.
func read[T any](s itf.State, name string) map[int]T {
	value, _ := s.Var(name)
	got, err := itf.Decode[map[int]T](value)
	if err != nil {
		panic(err)
	}
	return got
}

func anyServer(s itf.State, holds func(n int) bool) bool {
	found := false
	for n := range read[string](s, "role") {
		found = holds(n) || found
	}
	return found
}

func TestRaftMBT(t *testing.T) {
	mbt.Run(t, mbt.Config[raftState]{
		Spec: "raft.qnt", Module: "raft", Invariant: "safe",
		Traces: 150, MaxSteps: 80, Seed: "1",
		Observe:   []string{"role", "term", "votedTerm", "votedFor", "leader", "log", "commit", "applied"},
		NewDriver: func() mbt.Driver[raftState] { return &raftDriver{} },
		// The test fails if the model never takes one of these steps.
		Require: map[string]mbt.CoverageGate{
			"timeoutNow":         mbt.Action("timeoutNow").AtLeast(1),
			"restart":            mbt.Action("restart").AtLeast(1),
			"propose":            mbt.Action("propose").AtLeast(1),
			"sendAppend":         mbt.Action("sendAppend").AtLeast(1),
			"receiveVote":        mbt.Action("receiveVote").AtLeast(1),
			"receiveVoteReply":   mbt.Action("receiveVoteReply").AtLeast(1),
			"receiveAppend":      mbt.Action("receiveAppend").AtLeast(1),
			"receiveAppendReply": mbt.Action("receiveAppendReply").AtLeast(1),
			"loseAppend":         mbt.Action("loseAppend").AtLeast(1),
			// Rare situations where consensus code tends to break.
			"command reaches an application": mbt.Reaches(func(s itf.State) bool {
				return anyServer(s, func(n int) bool { return len(read[[]int](s, "applied")[n]) > 0 })
			}).AtLeast(3),
			"server drops entries that were never committed": mbt.Transition(func(a, b itf.State) bool {
				return anyServer(a, func(n int) bool {
					before, after := read[[]entry](a, "log")[n], read[[]entry](b, "log")[n]
					return len(after) < len(before) || !slices.Equal(before, after[:len(before)])
				})
			}).AtLeast(3),
			"two leaders at once": mbt.Reaches(func(s itf.State) bool {
				leaders := 0
				anyServer(s, func(n int) bool {
					if read[string](s, "role")[n] == "Leader" {
						leaders++
					}
					return false
				})
				return leaders > 1
			}).AtLeast(3),
		},
	})
}
