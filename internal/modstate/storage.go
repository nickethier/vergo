package modstate

import (
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"slices"
	"strings"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
	"github.com/nickethier/vergo/internal/structured"
)

// ReceiverCheck binds the model's write log and every returned receiver
// snapshot to an independently declared frame. The allocation, erased error
// semantics and source correspondence still require independent review.
func ReceiverCheck(p *core.Program, frame []string) (StateCheck, error) {
	target, err := receiverTarget(p)
	if err != nil {
		return StateCheck{}, err
	}
	if frame == nil {
		return StateCheck{}, structured.ErrUnsupported
	}
	checks, err := structured.ReceiverFrames(p, frame)
	if err != nil {
		return StateCheck{}, err
	}
	source, err := storageDigest("receiver", p, frame)
	if err != nil {
		return StateCheck{}, err
	}
	return StateCheck{Version: StateVersion, Target: target, Source: source, Required: checks}, nil
}

func receiverTarget(p *core.Program) (mc.Target, error) {
	if p == nil || !p.WritableReceiver || p.Recursive || p.Step != nil || p.FailureState ||
		len(p.TypeArgs)+len(p.Unknown)+len(p.Callees)+len(p.Blocks) != 0 {
		return mc.Target{}, structured.ErrUnsupported
	}
	if err := core.Validate(p); err != nil {
		return mc.Target{}, err
	}
	// Only the flat receiver and the reviewed error construction of the
	// shop pilot are modeled here. Do not hide other erased effects.
	fn := p.Package + "." + p.Function
	for key := range core.ModelAssumptions([]*core.Program{p}) {
		switch key {
		case "writable_receiver", "error.nonNil", "access." + fn + ".arg000000", "erased." + fn + ".fmt.Errorf", "erased." + fn + ".variable":
		default:
			return mc.Target{}, fmt.Errorf("%w: %s", structured.ErrUnsupported, key)
		}
	}
	rec, name, ok := strings.Cut(p.Function, ".")
	if !ok || p.Package == "" || rec == "" || name == "" {
		return mc.Target{}, structured.ErrUnsupported
	}
	return mc.Target{Package: p.Package, Receiver: "*" + p.Package + "." + rec, Name: name}, nil
}

func storageDigest(parts ...any) ([32]byte, error) {
	data, err := json.Marshal([]any{"modular-storage", StateVersion, parts})
	if err != nil {
		return [32]byte{}, err
	}
	return sha256.Sum256(data), nil
}

// Snapshot names a symbolic term at a physical cell version. It is not
// evidence for any proposition about that term.
type Snapshot struct {
	owner   *storageState
	cell    structured.Cell
	version int
	term    uint32
}

func (v Snapshot) Term() uint32 { return v.term }

// Storage tracks a caller's explicit pre-call transitions in one fixed
// symbolic DAG. Object 1 is the receiver. Other allocations may include
// overlapping views. This caller frame is independent of ReceiverCheck's
// callee frame. Transition logs and path assumptions are model inputs,
// never inferred as faithful to source from the generated equalities.
type Storage struct{ *storageState }

type storageState struct {
	check        StateCheck
	terms        logic.Spec
	frame        []structured.Place
	old, current structured.Heap
	versions     map[structured.Cell]int
	step         int
	remaining    int
	work         int
}

func copyHeap(h structured.Heap) structured.Heap {
	out := slices.Clone(h)
	for i, o := range h {
		out[i].Fields = slices.Clone(o.Fields)
		out[i].Values = slices.Clone(o.Values)
	}
	return out
}

func NewStorage(p *core.Program, terms logic.Spec, entry structured.Heap, frame []structured.Place) (*Storage, error) {
	target, err := receiverTarget(p)
	if err != nil {
		return nil, err
	}
	if frame == nil || len(entry) == 0 || terms.Width != uint8(p.Bits) {
		return nil, structured.ErrUnsupported
	}
	// Validate the whole layout and frame before indexing the receiver.
	init := structured.Transition{Before: entry, After: entry, Frame: frame}
	if _, err := init.Obligations(logic.Origin{Program: p.Package + "." + p.Function, Site: "entry"}, terms); err != nil {
		return nil, err
	}
	rec := p.Records[p.Inputs[0]]
	if len(rec.Skipped) != 0 || len(rec.Fields) == 0 || len(rec.Fields) != len(entry[0].Fields) {
		return nil, structured.ErrUnsupported
	}
	for i, f := range rec.Fields {
		if f.Name != entry[0].Fields[i] || f.Type != "int64" || terms.Nodes[entry[0].Values[i]].Sort != logic.I64 {
			return nil, structured.ErrUnsupported
		}
	}
	var cells []structured.Cell
	for _, place := range frame {
		cell, err := entry.Resolve(place)
		if err != nil {
			return nil, err
		}
		cells = append(cells, cell)
	}
	source, err := storageDigest("caller", p, terms, entry, cells)
	if err != nil {
		return nil, err
	}
	terms.Inputs = slices.Clone(terms.Inputs)
	terms.Assumptions = slices.Clone(terms.Assumptions)
	terms.Nodes = slices.Clone(terms.Nodes)
	for i := range terms.Nodes {
		terms.Nodes[i].Args = slices.Clone(terms.Nodes[i].Args)
	}
	initial := copyHeap(entry)
	return &Storage{&storageState{
		check: StateCheck{Version: StateVersion, Target: target, Source: source},
		terms: terms, old: initial, current: initial, frame: slices.Clone(frame),
		versions: map[structured.Cell]int{}, remaining: logic.MaxBytes, work: 1 << 20,
	}}, nil
}

func (s *Storage) Old(place structured.Place) (Snapshot, error) {
	if s == nil || s.storageState == nil {
		return Snapshot{}, structured.ErrUnsupported
	}
	c, err := s.old.Resolve(place)
	if err != nil {
		return Snapshot{}, err
	}
	return Snapshot{owner: s.storageState, cell: c, term: s.old[c.Object-1].Values[c.Slot]}, nil
}

func (s *Storage) Read(place structured.Place) (Snapshot, error) {
	if s == nil || s.storageState == nil {
		return Snapshot{}, structured.ErrUnsupported
	}
	c, err := s.current.Resolve(place)
	if err != nil {
		return Snapshot{}, err
	}
	return Snapshot{owner: s.storageState, cell: c, version: s.versions[c], term: s.current[c.Object-1].Values[c.Slot]}, nil
}

// Current checks identity and freshness only. Reusing a fact would also
// require evidence for the fact and every intervening frame obligation.
func (s *Storage) Current(v Snapshot, place structured.Place) bool {
	now, err := s.Read(place)
	return err == nil && v == now
}

// Step records one simultaneous assignment. Later steps start at this
// post-state. Even a same-value write consumes the old physical version.
// The returned check includes all preceding obligations in order.
func (s *Storage) Step(after structured.Heap, writes []structured.Write) (StateCheck, error) {
	if s == nil || s.storageState == nil {
		return StateCheck{}, structured.ErrUnsupported
	}
	t := structured.Transition{Before: s.current, After: after, Frame: s.frame, Writes: writes}
	target := s.check.Target
	at := logic.Origin{Program: target.Receiver + "." + target.Name, Site: fmt.Sprintf("before-call/%d", s.step)}
	checks, err := t.Obligations(at, s.terms)
	if err != nil {
		return StateCheck{}, err
	}
	// Bound cumulative projection work and copying of earlier checks.
	cost := (len(s.terms.Inputs)+len(s.terms.Nodes)+len(s.terms.Assumptions)+len(s.frame)+len(writes)+1)*len(checks) + len(s.check.Required)
	if cost > s.work {
		return StateCheck{}, logic.ErrLimit
	}
	budget := s.remaining
	for _, c := range checks {
		budget -= len(c.Claim.Bytes()) + len(c.Origin.Site) + len(c.Origin.Program)
	}
	if budget < 0 || len(checks) > logic.MaxItems-len(s.check.Required) {
		return StateCheck{}, logic.ErrLimit
	}
	// Place has opaque view fields. Bind physical addresses explicitly.
	type update struct {
		Cell  structured.Cell
		Value uint32
	}
	var log []update
	for _, w := range writes {
		cell, err := s.current.Resolve(w.Target)
		if err != nil {
			return StateCheck{}, err
		}
		log = append(log, update{cell, w.Value})
	}
	digest, err := storageDigest(s.check.Source, after, log)
	if err != nil {
		return StateCheck{}, err
	}
	s.step++
	for _, w := range log {
		s.versions[w.Cell] = s.step
	}
	// A different observed term is also stale while its frame equality
	// is pending, even if the supplied write log omitted the address.
	for i, o := range after {
		for j, id := range o.Values {
			if s.current[i].Values[j] != id {
				s.versions[structured.Cell{Object: uint32(i + 1), Slot: j}] = s.step
			}
		}
	}
	s.current = copyHeap(after)
	s.remaining = budget
	s.work -= cost
	s.check.Source = digest
	s.check.Required = append(s.check.Required, checks...)
	out := s.check
	out.Required = slices.Clone(out.Required)
	for i, e := range out.Required {
		claim := *e.Claim
		out.Required[i].Claim = &claim
	}
	return out, nil
}
