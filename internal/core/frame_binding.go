package core

import "golang.org/x/tools/go/ssa"

// A frameSlot captures either an immutable operand or the canonical key
// of a live cell. The store belongs to the current path, never to the slot.
// Resolve aliases before binding. Nil pointers and absent interfaces have
// no readable slot and retain their own type and nilness at the call site.
// Slots exist only during lowering and never escape into serialized IR.
type frameSlot struct {
	key    ssa.Value
	typ    string
	frozen *Expr
}

func liveCell(key ssa.Value, typ string) frameSlot {
	return frameSlot{key: key, typ: typ}
}

func frozenValue(v *Expr) frameSlot { return frameSlot{frozen: v} }

func (s frameSlot) valueType() string {
	if s.frozen != nil {
		return s.frozen.Type
	}
	return s.typ
}

func (s frameSlot) load(store bindings) *Expr {
	if s.key == nil {
		return s.frozen
	}
	if v := store[s.key]; v != nil && s.typ != "" && v.Type == s.typ {
		return v
	}
	return nil
}

// A write must replace an initialized cell of the declared type. An
// earlier value capture continues to point to the previous expression.
func (s frameSlot) write(store bindings, v *Expr) bool {
	if s.key == nil || v == nil || v.Type != s.typ || s.load(store) == nil {
		return false
	}
	store[s.key] = v
	return true
}

// Each exit resumes the saved caller with that path's store and outcome.
// A continuation can run on multiple branches. It must not mutate saved
// caller bindings or capture one branch's store for the next branch.
type frameContinuation[Store, Outcome any] func(after Store, outcome Outcome, depth int) (*Node, error)

// Interface tokens can cross a phi or an inlined return, but they must
// never become ordinary value operands in the serialized program.
func (l *lowering) frameOperand(env bindings, v ssa.Value) *Expr {
	if l.variants.covers(v.Type()) {
		return l.value(env, v)
	}
	if nilInterface(v) {
		return &Expr{Op: "nil-interface"}
	}
	if _, ok := l.interfaceValue(env, v); ok {
		return env[v]
	}
	return l.value(env, v)
}

type frameResult struct {
	value  *Expr
	checks []*Expr
}

// Inline a single-result acyclic call through the ordinary SSA walker.
// Each normal exit continues on its own path, carrying the ordered checks.
// A panic terminates that path and never runs the caller suffix.
func (l *lowering) enterFrame(child *lowering, call *ssa.Call, index int, inputs bindings, checks []*Expr, resume frameContinuation[bindings, frameResult]) (*Node, error) {
	if l.frameDepth >= maxIRDepth || len(child.f.Blocks) == 0 {
		return nil, l.fail(call, "missing or excessive inline call frames").because(errLimit)
	}
	l.frameDepth++
	defer func() { l.frameDepth-- }()
	resumed := false
	child.resume = func(after bindings, result frameResult, depth int) (*Node, error) {
		// The enclosing block already paid for its first traversal.
		if resumed && !l.work.charge(len(call.Block().Instrs)-index-1, maxIRSize) {
			return nil, l.fail(call, "excessive frame continuation work").because(errLimit)
		}
		resumed = true
		return resume(after, result, depth)
	}
	return child.walk(nil, child.f.Blocks[0], inputs, checks)
}
