package core

import (
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strconv"

	"golang.org/x/tools/go/ssa"
)

// A stable local map has at most this many constant keys. Each dynamic
// traversal chooses one of keys! orders and expansion multiplies across
// traversals, so the shared work budget bounds the product.
const (
	maxStableKeys = 4
	maxOrderWork  = 8 * maxMapWork
)

// A stable key is a constant of the map's key type, ordered by its Go value.
// Orders are numbered lexicographically over this ordering.
type stableKey struct {
	rank uint64
	expr *Expr
}

// One state per path. Entries are complete once the first traversal starts,
// so forks share them. Iterators and pending Next tuples are path local.
type orderState struct {
	env     bindings
	entries map[uint64]*Expr
	keys    map[uint64]*Expr
	iters   map[*ssa.Range][]stableKey
	tuples  map[*ssa.Next][3]*Expr
	visits  int // dynamic traversals so far
}

func (s orderState) fork() orderState {
	s.env = maps.Clone(s.env)
	s.iters = maps.Clone(s.iters)
	s.tuples = maps.Clone(s.tuples)
	return s
}

// Each dynamic traversal of a fresh local map receives its own synthetic
// witness input, appended after the Go parameters in execution order. A
// witness ranges over every order of the stable key set. This extra input
// belongs only to the root model: a Go caller cannot supply an order.
func (l *lowering) stableRange(env bindings, m *ssa.MakeMap, it *ssa.Range) (*Program, error) {
	mt := m.Type().Underlying().(*types.Map)
	key := l.typ(mt.Key())
	if key != "bool" && key != "uint8" || l.typ(mt.Elem()) != "uint8" {
		return nil, l.fail(it, "expected a local map[bool]uint8 or map[uint8]uint8")
	}
	// Check stability even on paths skipped by every order (empty map).
	// Traversals may repeat, but no write follows the first one.
	initialized := false
	for _, b := range l.f.Blocks {
		for _, inst := range b.Instrs {
			switch v := inst.(type) {
			case *ssa.MakeMap:
				if v != m {
					return nil, l.fail(v, "expected one local map")
				}
				if err := l.checkLiteral(v); err != nil {
					return nil, err
				}
			case *ssa.MapUpdate:
				if initialized || b != it.Block() || v.Map != m {
					return nil, l.fail(v, "mutation during map iteration")
				}
			case *ssa.Range:
				if v.X != m {
					return nil, l.fail(v, "expected ranges over one local map")
				}
				initialized = true
			case *ssa.Next, *ssa.Extract, *ssa.Phi, *ssa.If, *ssa.Jump, *ssa.Return, *ssa.BinOp:
			default:
				return nil, l.fail(inst, "unsupported stable range operation")
			}
		}
	}
	p := l.p
	l.initLocations()
	base := len(p.Inputs)
	witness := func(i, keys int) *Expr {
		return &Expr{Op: "arg", Type: orderWitnessType(keys), ID: base + i}
	}
	state := orderState{env: env, entries: map[uint64]*Expr{}, keys: map[uint64]*Expr{}, iters: map[*ssa.Range][]stableKey{}, tuples: map[*ssa.Next][3]*Expr{}}
	traversals, keys := 0, -1
	var err error
	p.Entry, err = l.orderBlock(state, nil, it.Block(), -1, func(s orderState, set []stableKey) *Expr {
		if keys >= 0 && keys != len(set) {
			return nil
		}
		keys = len(set)
		traversals = max(traversals, s.visits)
		return witness(s.visits-1, keys)
	})
	if err != nil {
		return nil, err
	}
	// The historical convention covers a single traversal of a Boolean map.
	if key != "bool" || traversals != 1 {
		p.MapTraversals, p.MapKeys = traversals, keys
	}
	for range traversals {
		p.Inputs = append(p.Inputs, orderWitnessType(keys))
	}
	p.MapOrder = true
	p.Version = wireVersion(valueIR | mapOrderWitness)
	return p, nil
}

// A Boolean witness suffices for at most two orders. Larger key sets use a
// byte numbering the lexicographic orders, with every larger value selecting
// the last order, so every value of the witness type is admissible.
func orderWitnessType(keys int) string {
	if keys <= 2 {
		return "bool"
	}
	return "uint8"
}

func factorial(n int) int {
	f := 1
	for i := 2; i <= n; i++ {
		f *= i
	}
	return f
}

// permutations returns every order of keys, lexicographically by rank.
func permutations(keys []stableKey) [][]stableKey {
	if len(keys) == 0 {
		return [][]stableKey{nil}
	}
	var out [][]stableKey
	for i, k := range keys {
		rest := slices.Concat(keys[:i], keys[i+1:])
		for _, tail := range permutations(rest) {
			out = append(out, append([]stableKey{k}, tail...))
		}
	}
	return out
}

// Select among orders with the witness. A Boolean witness takes the last
// order when true, so a Boolean map tries true first exactly when it is
// true. A byte witness compares against each order number but the last.
func chooseOrder(s orderState, w *Expr, orders [][]stableKey, i int, visit func(orderState, []stableKey) (*Node, error)) (*Node, error) {
	if w.Type == "bool" {
		return walkBranch(&Node{}, w, s, orderState.fork, func(s orderState, edge int) (*Node, error) {
			if edge == 0 {
				return visit(s, orders[len(orders)-1])
			}
			return visit(s, orders[0])
		})
	}
	if i == len(orders)-1 {
		return visit(s, orders[i])
	}
	cond := &Expr{Op: token.EQL.String(), Type: "bool", Args: []*Expr{w, {Op: "const", Type: w.Type, Value: strconv.Itoa(i)}}}
	return walkBranch(&Node{}, cond, s, orderState.fork, func(s orderState, edge int) (*Node, error) {
		if edge == 0 {
			return visit(s, orders[i])
		}
		return chooseOrder(s, w, orders, i+1, visit)
	})
}

// Follow the actual Next/Extract edges and simultaneous phi assignments from
// block b, starting at instruction i, or after the phis when i is negative.
// Only constant keys, total byte arithmetic, comparisons and resolved
// branches are admitted. Each executed Range forks on its own witness.
func (l *lowering) orderBlock(s orderState, from, b *ssa.BasicBlock, i int, witness func(orderState, []stableKey) *Expr) (*Node, error) {
	if i < 0 {
		if !l.work.charge(len(b.Instrs), maxOrderWork) {
			return nil, l.fail(b.Instrs[0], "map range expansion limit")
		}
		start, err := l.bindPhis(from, b, s.env)
		if err != nil {
			return nil, err
		}
		i = start
	}
	read := l.operands(s.env)
	for ; i < len(b.Instrs); i++ {
		switch v := b.Instrs[i].(type) {
		case *ssa.MakeMap:
		case *ssa.MapUpdate:
			k, ok := v.Key.(*ssa.Const)
			key, value := read(v.Key), read(v.Value)
			if !ok || key == nil || key.Op != "const" || value == nil {
				return nil, l.fail(v, "expected a constant key and scalar value")
			}
			rank := uint64(0)
			if k.Value.Kind() == constant.Bool {
				if constant.BoolVal(k.Value) {
					rank = 1
				}
			} else if rank, ok = constant.Uint64Val(k.Value); !ok {
				return nil, l.fail(v, "expected a constant key and scalar value")
			}
			s.entries[rank], s.keys[rank] = value, key
			if len(s.entries) > maxStableKeys {
				return nil, l.fail(v, "too many stable map keys")
			}
		case *ssa.Range:
			var set []stableKey
			for _, rank := range slices.Sorted(maps.Keys(s.keys)) {
				set = append(set, stableKey{rank, s.keys[rank]})
			}
			s.visits++
			w := witness(s, set)
			if w == nil {
				return nil, l.fail(v, "inconsistent stable key set")
			}
			next := i + 1
			return chooseOrder(s, w, permutations(set), 0, func(s orderState, order []stableKey) (*Node, error) {
				s.iters[v] = order
				return l.orderBlock(s, from, b, next, witness)
			})
		case *ssa.Next:
			r, ok := v.Iter.(*ssa.Range)
			rest, started := s.iters[r]
			if !ok || !started {
				return nil, l.fail(v, "unsupported map iterator")
			}
			tuple := [3]*Expr{boolLiteral(false)}
			if len(rest) > 0 {
				k := rest[0]
				tuple = [3]*Expr{boolLiteral(true), k.expr, s.entries[k.rank]}
				s.iters[r] = rest[1:]
			}
			s.tuples[v] = tuple
		case *ssa.Extract:
			n, ok := v.Tuple.(*ssa.Next)
			tuple, seen := s.tuples[n]
			if !ok || !seen || tuple[v.Index] == nil {
				return nil, l.fail(v, "unsupported range tuple")
			}
			s.env[v] = tuple[v.Index]
		case *ssa.BinOp:
			e := l.binary(v, read)
			if e == nil {
				return nil, l.fail(v, "unsupported range arithmetic")
			}
			switch v.Op {
			case token.EQL, token.NEQ:
				// Fold constant comparisons so branches on keys resolve.
				if x, y := e.Args[0], e.Args[1]; x.Op == "const" && y.Op == "const" && x.Type == y.Type {
					e = boolLiteral((x.Value == y.Value) == (v.Op == token.EQL))
				}
			case token.ADD, token.SUB, token.MUL, token.AND, token.OR, token.XOR:
				if e.Type != "uint8" {
					return nil, l.fail(v, "expected byte arithmetic")
				}
			default:
				return nil, l.fail(v, "unsupported range arithmetic")
			}
			s.env[v] = e
		case *ssa.Jump:
			return l.orderBlock(s, b, b.Succs[0], -1, witness)
		case *ssa.If:
			c := read(v.Cond)
			if c == nil || c.Op != "const" || c.Type != "bool" {
				return nil, l.fail(v, "unresolved range branch")
			}
			next := b.Succs[1]
			if c.Value == "true" {
				next = b.Succs[0]
			}
			return l.orderBlock(s, b, next, -1, witness)
		case *ssa.Return:
			e := read(v.Results[0])
			if e == nil {
				return nil, l.fail(v, "unresolved range result")
			}
			n := &Node{Kind: "return", Values: []*Expr{e}}
			l.p.locations.exits[n] = l.site(v)
			return n, nil
		default:
			return nil, l.fail(b.Instrs[i], "unsupported range operation")
		}
	}
	return nil, l.fail(b.Instrs[len(b.Instrs)-1], "missing terminator")
}

// Witnesses are the trailing inputs. The historical form has exactly one
// Boolean witness and records no traversal count.
func (p *Program) mapWitnesses() int {
	switch {
	case !p.MapOrder:
		return 0
	case p.MapTraversals == 0:
		return 1
	}
	return p.MapTraversals
}

// MapOrders returns the number of distinct orders each witness selects.
func (p *Program) MapOrders() int {
	if p.MapTraversals == 0 {
		return 2
	}
	return factorial(p.MapKeys)
}

func (p *Program) validMapOrder() bool {
	n := p.mapWitnesses()
	first := len(p.Inputs) - n
	if p.MapTraversals < 0 || p.MapKeys < 0 || p.MapKeys > maxStableKeys ||
		p.MapTraversals == 0 && p.MapKeys != 0 || n < 1 || first < 0 ||
		len(p.Callees) != 0 || p.Step != nil || len(p.Blocks) != 0 || len(p.Slots) != 0 ||
		!scalarTypes(p.Inputs) || len(p.Results) != 1 || !scalarTypes(p.Results) {
		return false
	}
	typ := orderWitnessType(p.MapKeys)
	for _, t := range p.Inputs[first:] {
		if t != typ {
			return false
		}
	}
	// A witness only selects among orders. It never flows into a value, and
	// the first traversal always begins at the entry.
	orders := p.MapOrders()
	test := func(c *Expr) (int, bool) {
		if c == nil {
			return 0, false
		}
		w := c
		if typ != "bool" {
			if c.Op != token.EQL.String() || c.Type != "bool" || len(c.Args) != 2 {
				return 0, false
			}
			w = c.Args[0]
			k, err := strconv.Atoi(c.Args[1].Value)
			if c.Args[1].Op != "const" || c.Args[1].Type != typ || len(c.Args[1].Args) != 0 || err != nil || k < 0 || k >= orders-1 || strconv.Itoa(k) != c.Args[1].Value {
				return 0, false
			}
		}
		if w.Op != "arg" || w.Type != typ || len(w.Args) != 0 || w.ID < first || w.ID >= len(p.Inputs) {
			return 0, false
		}
		return w.ID, true
	}
	var free func(*Expr) bool
	free = func(e *Expr) bool {
		if e == nil {
			return true
		}
		if e.Op == "arg" && e.ID >= first {
			return false
		}
		return !slices.ContainsFunc(e.Args, func(e *Expr) bool { return !free(e) })
	}
	var node func(*Node) bool
	node = func(n *Node) bool {
		if n == nil {
			return true
		}
		if _, ok := test(n.Cond); !ok && !free(n.Cond) {
			return false
		}
		for _, es := range append([][]*Expr{n.Values, n.Checks}, n.OnFailure...) {
			if slices.ContainsFunc(es, func(e *Expr) bool { return !free(e) }) {
				return false
			}
		}
		return node(n.Yes) && node(n.No)
	}
	if p.Entry == nil || p.Entry.Kind != "branch" || p.Entry.Cond == nil {
		return false
	}
	if id, ok := test(p.Entry.Cond); !ok || id != first {
		return false
	}
	return node(p.Entry)
}

// OrderWitnesses returns the position of the first synthetic order witness
// binder. A receipt can be read without its IR, so check that the recorded
// binders match the recorded traversal domain.
func (r RenderInterface) OrderWitnesses() (int, bool) {
	if r.MapTraversals < 0 || r.MapKeys < 0 || r.MapKeys > maxStableKeys || r.MapTraversals == 0 && r.MapKeys != 0 {
		return 0, false
	}
	if !r.MapOrder {
		return len(r.Binders), r.MapTraversals == 0
	}
	first := len(r.Binders) - max(r.MapTraversals, 1)
	if first < 0 {
		return 0, false
	}
	typ := orderWitnessType(r.MapKeys)
	for _, b := range r.Binders[first:] {
		if b.Padding || b.Value.GoType != typ || typ == "bool" && b.Value.LeanType != "Bool" {
			return 0, false
		}
	}
	return first, true
}
