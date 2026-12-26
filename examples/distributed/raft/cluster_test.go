package raft

import (
	"errors"
	"fmt"
	"io"
	"slices"
	"strconv"
	"sync"
	"time"

	"github.com/hashicorp/go-hclog"
	"github.com/hashicorp/raft"
)

// long is longer than any trace, so that no timer of raft's own fires.
// Only CommitTimeout stays short: it makes a leader offer its next request.
const long = 10000 * time.Hour

var errLost = errors.New("lost by the network")

// request is one call from a server to a peer. raft waits in the call until
// the test says what the network did with it.
type request struct {
	from, to  int
	command   any // *raft.RequestVoteRequest or *raft.AppendEntriesRequest
	reply     any // where the caller reads the answer
	answer    any // what the receiver answered
	done      chan error
	abandoned bool // the sender has stopped
}

func (r *request) term() int {
	switch c := r.command.(type) {
	case *raft.RequestVoteRequest:
		return int(c.Term)
	case *raft.AppendEntriesRequest:
		return int(c.Term)
	}
	panic("unknown request")
}

// network holds every request until the test moves it.
type network struct {
	mu      sync.Mutex
	waiting []*request
}

func (n *network) call(from, to int, command, reply any, closed <-chan struct{}) error {
	r := &request{from: from, to: to, command: command, reply: reply, done: make(chan error, 1)}
	n.mu.Lock()
	n.waiting = append(n.waiting, r)
	n.mu.Unlock()
	select {
	case err := <-r.done:
		return err
	case <-closed:
		return errLost
	}
}

// take removes and returns the requests that match.
func (n *network) take(match func(*request) bool) []*request {
	n.mu.Lock()
	defer n.mu.Unlock()
	var found []*request
	n.waiting = slices.DeleteFunc(n.waiting, func(r *request) bool {
		if match(r) {
			found = append(found, r)
			return true
		}
		return false
	})
	return found
}

// transport is one server's link to the network.
type transport struct {
	id     int
	net    *network
	in     chan raft.RPC
	closed chan struct{}
}

func address(id int) raft.ServerAddress { return raft.ServerAddress(strconv.Itoa(id)) }

func number[T ~string | ~[]byte](id T) int {
	if len(id) == 0 {
		return 0
	}
	n, err := strconv.Atoi(string(id))
	if err != nil {
		panic(err)
	}
	return n
}

func (t *transport) Consumer() <-chan raft.RPC     { return t.in }
func (t *transport) LocalAddr() raft.ServerAddress { return address(t.id) }
func (t *transport) AppendEntriesPipeline(raft.ServerID, raft.ServerAddress) (raft.AppendPipeline, error) {
	return nil, raft.ErrPipelineReplicationNotSupported
}
func (t *transport) AppendEntries(id raft.ServerID, _ raft.ServerAddress, args *raft.AppendEntriesRequest, resp *raft.AppendEntriesResponse) error {
	sent := *args // raft reuses args for the next request
	return t.net.call(t.id, number(id), &sent, resp, t.closed)
}
func (t *transport) RequestVote(id raft.ServerID, _ raft.ServerAddress, args *raft.RequestVoteRequest, resp *raft.RequestVoteResponse) error {
	return t.net.call(t.id, number(id), args, resp, t.closed)
}
func (t *transport) InstallSnapshot(raft.ServerID, raft.ServerAddress, *raft.InstallSnapshotRequest, *raft.InstallSnapshotResponse, io.Reader) error {
	return errors.New("no snapshots in this test")
}
func (t *transport) TimeoutNow(raft.ServerID, raft.ServerAddress, *raft.TimeoutNowRequest, *raft.TimeoutNowResponse) error {
	return errors.New("the test sends TimeoutNow itself")
}
func (t *transport) EncodePeer(_ raft.ServerID, a raft.ServerAddress) []byte { return []byte(a) }
func (t *transport) DecodePeer(b []byte) raft.ServerAddress                  { return raft.ServerAddress(b) }
func (t *transport) SetHeartbeatHandler(func(raft.RPC))                      {}

// machine is the application behind a server. It keeps the commands in order.
type machine struct {
	mu       sync.Mutex
	commands []int
}

func (m *machine) Apply(l *raft.Log) any {
	m.mu.Lock()
	defer m.mu.Unlock()
	m.commands = append(m.commands, number(l.Data))
	return nil
}
func (m *machine) Snapshot() (raft.FSMSnapshot, error) { return nil, errors.New("no snapshots") }
func (m *machine) Restore(io.ReadCloser) error         { return errors.New("no snapshots") }

// server is a raft server and the disk that outlives it.
type server struct {
	id    int
	disk  *raft.InmemStore
	raft  *raft.Raft
	fsm   *machine
	trans *transport
}

func config(id int) *raft.Config {
	c := raft.DefaultConfig()
	c.LocalID = raft.ServerID(strconv.Itoa(id))
	c.HeartbeatTimeout, c.ElectionTimeout, c.LeaderLeaseTimeout, c.SnapshotInterval = long, long, long, long
	c.CommitTimeout = time.Millisecond
	c.MaxAppendEntries = 1 // BATCH in the model
	c.PreVoteDisabled = true
	c.Logger = hclog.NewNullLogger()
	return c
}

func (s *server) start(net *network) error {
	s.fsm = &machine{}
	s.trans = &transport{id: s.id, net: net, in: make(chan raft.RPC), closed: make(chan struct{})}
	var err error
	s.raft, err = raft.NewRaft(config(s.id), s.fsm, s.disk, s.disk, raft.NewDiscardSnapshotStore(), s.trans)
	return err
}

func (s *server) stop() error {
	if s.raft == nil {
		return nil
	}
	close(s.trans.closed)
	err := s.raft.Shutdown().Error()
	s.raft = nil
	return err
}

// handle gives a request to the server and returns its answer.
func (s *server) handle(command any) (any, error) {
	answer := make(chan raft.RPCResponse, 1)
	s.trans.in <- raft.RPC{Command: command, RespChan: answer}
	r := <-answer
	return r.Response, r.Error
}

func (s *server) entry(index uint64) (raft.Log, error) {
	var l raft.Log
	if err := s.disk.GetLog(index, &l); err != nil {
		return l, fmt.Errorf("server %d, entry %d: %w", s.id, index, err)
	}
	return l, nil
}
