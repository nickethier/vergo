package core

import (
	"cmp"
	"errors"
	"fmt"
	"go/token"
	"go/types"
	"iter"
	"maps"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// A function can call code that it gets from outside: a method of an interface,
// or a function in a parameter or a field. It can also ask for the time. Vergo
// does not know this code. The model lets each such call return any value of its
// type, unrelated to what every other call returns, so a proof holds for
// whatever the code does.
//
// The answers come from the world, which is a hidden input. Lean sees them as
// opaque functions of a key, and no two calls of one run have the same key.
// threadWorld makes the keys. A dependency itself is only a Bool that is true if
// it is not nil. The type of a value that the code itself puts into an interface
// is known, and such a value is never one of these.

// UnknownCallsKey names the assumption about calls to unknown code.
const UnknownCallsKey = "unknown_calls"

// These texts have everything that Vergo trusts about unknown code.
const (
	unknownCallsText  = "These calls run code that Vergo does not know: %s. The proof lets each of them return any value of its type, unrelated to all other calls. Vergo assumes that every such call returns, which excludes a panic, and that it changes nothing that the checked code uses."
	unknownInputsText = "An interface, function or logger that a rule gets as an input, also inside a struct, is not nil."
)

// unknownCallsAssumption is the assumption about these calls, and about the
// inputs of a rule if it has some that can be nil.
func unknownCallsAssumption(calls []string, inputs bool) string {
	var parts []string
	plain, callbacks, contexts := calledNames(calls)
	if len(plain) != 0 {
		parts = append(parts, fmt.Sprintf(unknownCallsText, strings.Join(plain, ", ")))
	}
	if len(callbacks) != 0 {
		parts = append(parts, fmt.Sprintf(callbacksText, strings.Join(callbacks, ", ")))
	}
	if contexts {
		parts = append(parts, contextsText)
	}
	if steady := steadyNames(calls); len(steady) != 0 {
		parts = append(parts, fmt.Sprintf(steadyText, strings.Join(steady, ", ")))
	}
	if inputs {
		parts = append(parts, unknownInputsText)
	}
	return strings.Join(parts, " ")
}

// parseUnknownCalls reads the text of unknownCallsAssumption.
func parseUnknownCalls(text string) (calls []string, inputs, ok bool) {
	text, inputs = strings.CutSuffix(text, unknownInputsText)
	text = strings.TrimSpace(text)
	if text == "" {
		return nil, inputs, inputs
	}
	// names takes the list from the start of the text.
	names := func(format string) []string {
		before, after, _ := strings.Cut(format, "%s")
		rest, ok := strings.CutPrefix(text, before)
		list, rest, found := strings.Cut(rest, after)
		if !ok || !found {
			return nil
		}
		text = strings.TrimSpace(rest)
		return strings.Split(list, ", ")
	}
	calls = names(unknownCallsText)
	for _, name := range names(callbacksText) {
		calls = append(calls, name+askedTimes)
	}
	if rest, found := strings.CutPrefix(text, contextsText); found {
		calls, text = append(calls, contextsUsed), strings.TrimSpace(rest)
	}
	for _, name := range names(steadyText) {
		calls = append(calls, name+steadyMark)
	}
	if text != "" || len(calls) == 0 {
		return nil, false, false
	}
	return calls, inputs, true
}

const (
	// dependencyFlag is the type of a value whose code Vergo does not know.
	dependencyFlag = "dependency.nonNil"

	worldOp  = "world"  // the key for call ID, in front of the key in its argument
	answerOp = "answer" // part ID of what call Value returns for the key in its argument
	answers  = "answers"

	// timePartOp is an answer that is a field of a time.Time: wall, or ext in the
	// next part. A rule about times can use that this time is well formed.
	timePartOp = "answer-time"
)

// A Program with one of these reaches a call to unknown code.
const (
	worldStart = 1 // the root, whose world is empty at first
	worldInput = 2 // a function that gets its world as the last input
)

// isDependency reports whether a value of type t can be a dependency.
func isDependency(t types.Type) bool {
	switch u := types.Unalias(t).Underlying().(type) {
	case *types.Interface:
		_, parameter := types.Unalias(t).(*types.TypeParam)
		return !parameter && !isError(t) && u.NumMethods() != 0
	case *types.Signature:
		return true
	}
	return false
}

// dependencyList reports whether t is a slice of interfaces, each of which can be
// a dependency. A slice of functions has no model.
func dependencyList(t types.Type) bool {
	s, ok := t.Underlying().(*types.Slice)
	return ok && types.IsInterface(s.Elem()) && isDependency(s.Elem())
}

func timeCall(f *ssa.Function) string {
	if f != nil && f.Pkg != nil && f.Pkg.Pkg.Path() == "time" && f.Signature.Recv() == nil {
		switch f.Name() {
		case "Now", "Since", "Until", "Sleep":
			return f.Name()
		}
	}
	return ""
}

// ownCode reports whether f belongs to the module of root, or at least not to
// the standard library. What the standard library calls is part of Go.
func ownCode(f, root *ssa.Function) bool {
	return f.Pkg != nil && root.Pkg != nil && ownPath(f.Pkg.Pkg.Path(), root.Pkg.Pkg.Path())
}

// asksOutside reports whether f may call unknown code. In the standard library
// only net/url does, with its addressQuestions.
func asksOutside(f, root *ssa.Function) bool {
	return ownCode(f, root) || f.Pkg != nil && f.Pkg.Pkg.Path() == addressPackage
}

// ownPath reports whether package path is not in the standard library. Code in
// package from can use it. A module without a dot in its path has that first
// element in all its packages.
func ownPath(path, from string) bool {
	first, _, _ := strings.Cut(path, "/")
	own, _, _ := strings.Cut(from, "/")
	return first == own || strings.Contains(first, ".")
}

// callsUnknown reports whether f reaches a call to unknown code.
func callsUnknown(root *ssa.Function) bool {
	for range unknownCallSites(root) {
		return true
	}
	return false
}

// answerStructs returns the structs that unknown code returns to f, and to the
// functions that f calls.
func answerStructs(f *ssa.Function) (structs []types.Type) {
	for c := range unknownCallSites(f) {
		for v := range c.Call.Signature().Results().Variables() {
			structs = append(structs, v.Type())
		}
	}
	return structs
}

// callsHole reports whether f reaches code that a search took out.
func callsHole(f *ssa.Function) bool {
	if hasHoles(f.Prog) {
		for c := range unknownCallSites(f) {
			if isHole(c.Call.StaticCallee()) {
				return true
			}
		}
	}
	return false
}

func unknownCallSites(root *ssa.Function) iter.Seq[*ssa.Call] {
	return func(yield func(*ssa.Call) bool) { yieldUnknownCalls(root, yield) }
}

func yieldUnknownCalls(root *ssa.Function, yield func(*ssa.Call) bool) {
	seen := map[*ssa.Function]bool{root: true}
	holes := holeFinder(root.Prog)
	for pending := []*ssa.Function{root}; len(pending) != 0 && len(seen) < 1<<12; {
		f := pending[0]
		pending = pending[1:]
		asks := asksOutside(f, root)
		if !asks && !holes(f) {
			continue
		}
		if f.Pkg != nil {
			buildBody(f) // A wrapper has its body from the start.
		}
		for _, b := range f.Blocks {
			for _, inst := range b.Instrs {
				c, ok := inst.(*ssa.Call)
				if !ok {
					continue
				}
				callee := c.Call.StaticCallee()
				if callee == nil {
					if _, builtin := c.Call.Value.(*ssa.Builtin); !builtin && asks && isDependency(c.Call.Value.Type()) && !yield(c) {
						return
					}
					continue
				}
				kind, _ := standFor(callee)
				if kind != "" || timeCall(callee) != "" || addressQuestion(callee) != "" || environmentCall(callee) != "" || randomCall(callee) != "" || parseFloatCall(callee) || logMethod(callee) || isHole(callee) {
					if (asks || isHole(callee)) && !yield(c) {
						return
					}
					continue
				}
				if !seen[callee] {
					seen[callee] = true
					pending = append(pending, callee)
				}
			}
		}
	}
}

// unknownName names what a call runs, for people.
func (l *lowering) unknownName(c *ssa.Call) string {
	if c.Call.IsInvoke() {
		if named, ok := types.Unalias(c.Call.Value.Type()).(*types.Named); ok {
			return named.Obj().Name() + "." + c.Call.Method.Name()
		}
		return c.Call.Method.Name()
	}
	if load, ok := c.Call.Value.(*ssa.UnOp); ok && load.Op == token.MUL {
		if a, ok := load.X.(*ssa.FieldAddr); ok {
			holder := a.X.Type().Underlying().(*types.Pointer).Elem()
			name := holder.Underlying().(*types.Struct).Field(a.Field).Name()
			if named, ok := types.Unalias(holder).(*types.Named); ok {
				name = named.Obj().Name() + "." + name
			}
			return name
		}
	}
	if f, ok := c.Call.Value.(*ssa.Field); ok {
		name := f.X.Type().Underlying().(*types.Struct).Field(f.Field).Name()
		if named, ok := types.Unalias(f.X.Type()).(*types.Named); ok {
			name = named.Obj().Name() + "." + name
		}
		return name
	}
	if p, ok := c.Call.Value.(*ssa.Parameter); ok {
		return l.f.Name() + "." + p.Name()
	}
	if named, ok := types.Unalias(c.Call.Value.Type()).(*types.Named); ok {
		return named.Obj().Name()
	}
	return "a function value in " + l.f.Name()
}

// handedOver says why unknown code must not get a value of type t. It returns ""
// if the code reads nothing that the value leads to later. checkHandovers checks
// that for pointers, slices and maps.
func handedOver(t types.Type) string {
	return handedPart(t, nil)
}

func handedPart(t types.Type, outer []types.Type) string {
	t = types.Unalias(t)
	if isTime(t) || isError(t) || isDependency(t) && types.IsInterface(t) || slices.Contains(outer, t) {
		return ""
	}
	if len(outer) > maxIRDepth {
		return "a value of type " + t.String()
	}
	outer = append(slices.Clip(outer), t)
	switch u := t.Underlying().(type) {
	case *types.Basic:
		if u.Kind() != types.UnsafePointer {
			return ""
		}
	case *types.Array:
		return handedPart(u.Elem(), outer)
	case *types.Slice:
		return handedPart(u.Elem(), outer)
	case *types.Map:
		return cmp.Or(handedPart(u.Key(), outer), handedPart(u.Elem(), outer))
	case *types.Struct:
		for f := range u.Fields() {
			if why := handedPart(f.Type(), outer); why != "" {
				return why
			}
		}
		return ""
	case *types.Pointer:
		if structPointer(t) == nil {
			return "a pointer"
		}
		return "" // See handsOver.
	case *types.Signature:
		return functionPart
	}
	return "a value of type " + t.String()
}

// sharedPart names a part of a value of type t that leads to a variable, or "".
func sharedPart(t types.Type) string {
	refs, _ := references(t)
	if len(refs) == 0 {
		return ""
	}
	switch refs[0].kind {
	case 's':
		return "a slice"
	case 'm':
		return "a map"
	}
	return "a pointer"
}

// unknownCall lowers a call to code that Vergo does not know. A nil dependency
// panics before the call.
func (l *lowering) unknownCall(b *ssa.BasicBlock, j int, env bindings, checks *[]*Expr, stores []ReceiverStore) (n *Node, handled bool, err error) {
	if v, ok := b.Instrs[j].(*ssa.Extract); ok {
		if tuple := env[v.Tuple]; tuple != nil && tuple.Op == answers {
			env[v] = tuple.Args[v.Index]
			return nil, true, nil
		}
		return nil, false, nil
	}
	c, ok := b.Instrs[j].(*ssa.Call)
	if !ok {
		return nil, false, nil
	}
	callee := c.Call.Value
	if f := c.Call.StaticCallee(); f != nil {
		if isHole(f) {
			env[c], err = l.unknownAnswer(c, f.Name(), c.Type())
			return nil, true, err
		}
		if name := cmp.Or(addressQuestion(f), environmentCall(f)); name != "" {
			if addressQuestion(f) != "" && !hasHoles(l.f.Prog) && l.parsesAgain() {
				name += steadyMark
				key, err := l.steadyKey(env, c, name)
				if err == nil {
					env[c], err = l.unknownAnswer(c, name, c.Type(), key)
				}
				return nil, true, err
			}
			env[c], err = l.unknownAnswer(c, name, c.Type())
			return nil, true, err
		}
		if parseFloatCall(f) {
			n, err := l.parseFloat(b, j, env, c, *checks, stores)
			return n, true, err
		}
		if name := randomCall(f); name != "" {
			n, err := l.randomNumber(b, j, env, c, name, checks, stores)
			return n, true, err
		}
		if kind, _ := standFor(f); kind != "" {
			n, err := l.standStep(b, j, c, env, *checks, stores)
			return n, true, err
		}
		if l.loggers && defaultLogger(f) {
			env[c] = &Expr{Op: "const", Type: dependencyFlag, Value: "true"}
			return nil, true, nil
		}
		if !logMethod(f) {
			return nil, timeCall(f) != "", l.timeAnswer(env, c, checks)
		}
		callee = c.Call.Args[0]
	}
	if _, builtin := callee.(*ssa.Builtin); builtin || l.typ(callee.Type()) != dependencyFlag {
		return nil, false, nil
	}
	if _, literal := c.Call.Value.(*ssa.MakeClosure); literal || l.callsCallback(c) || l.functions[c.Call.Value] != nil || l.factoryCode != nil {
		return nil, false, nil
	}
	flag := l.value(env, callee)
	if flag == nil || flag.Type != dependencyFlag {
		return nil, false, nil
	}
	log := logMethod(c.Call.StaticCallee())
	if !log {
		if err := l.exchange(env, c); err != nil {
			return nil, true, err
		}
	} else if err := l.writeLog(env, c); err != nil {
		return nil, true, err
	}
	known := &Expr{Op: "!=", Type: "bool", Args: []*Expr{flag, {Op: "const", Type: dependencyFlag, Value: "false"}}}
	switch {
	case flag.Op == "const" && flag.Value == "false":
		n := &Node{Kind: "panic", Checks: *checks, ReceiverStores: stores}
		l.p.locations.exits[n] = l.site(c)
		return n, true, nil
	case !nonNil(l.facts, flag):
		if !l.work.charge(1, maxIRSize) {
			return nil, true, l.fail(c, "excessive path expansion").because(errLimit)
		}
		n, err = walkBranch(&Node{Checks: *checks, ReceiverStores: stores}, known, env, maps.Clone[bindings], func(path bindings, edge int) (*Node, error) {
			if edge == 1 {
				n := &Node{Kind: "panic"}
				l.p.locations.exits[n] = l.site(c)
				return n, nil
			}
			facts := l.facts
			defer func() { l.facts = facts }()
			l.facts = append(slices.Clip(facts), errorFact{flag, true})
			return l.walkTail(b, j, path, nil, nil)
		})
		return n, true, err
	}
	if log {
		return nil, true, nil
	}
	env[c], err = l.unknownAnswer(c, l.unknownName(c), c.Type())
	return nil, true, err
}

// exchange checks what the call c to unknown code hands over and gets.
func (l *lowering) exchange(env bindings, c *ssa.Call) error {
	if !l.unknownHere() {
		return l.fail(c, "call to code from outside in a function of the standard library")
	}
	if why := refusedExchange(c, l.resolve); why != nil {
		return l.fail(c, why.Error()).because(*why)
	}
	if err := l.handsOver(c); err != nil {
		return err
	}
	stand, _ := standFor(c.Call.StaticCallee())
	for i, a := range c.Call.Args {
		if i == 0 && stand != "" {
			continue // It is what the call goes to.
		}
		if onlyValues(a) {
			continue
		}
		t := ""
		if x := l.value(env, a); x != nil {
			t = x.Type
		} else if _, made := a.(*ssa.MakeMap); made {
			t = l.argument(a.Type()) // The model has what the code writes to it until now.
		}
		if isFunctionType(l.resolve(a.Type())) && (t != dependencyFlag || l.functions[a] != nil) {
			return l.fail(c, "call that hands a function to code from outside, which Vergo does not follow")
		}
		if t == "" {
			return l.unresolvedArgument(c)
		}
		if l.p.hidesMemory(t) {
			return l.fail(c, handsMemory).because(errHandsMemory)
		}
	}
	return nil
}

// otherKindStep lowers a method call on x, an interface that can hold one of the
// listed types or one that Vergo does not know. The path splits as in sealedStep.
// Once it has ruled out nil and all the listed types, the call is unknown code.
func (l *lowering) otherKindStep(b *ssa.BasicBlock, j int, c *ssa.Call, x *Expr, env bindings, checks []*Expr, stores []ReceiverStore) (*Node, error) {
	for kind := range 1 + len(l.p.Records[x.Type].Types) {
		if is, known := l.knownKind(x, kind); is || !known {
			return l.sealedStep(b, j, c, x, env, checks, stores)
		}
	}
	err := l.exchange(env, c)
	if err == nil {
		env[c], err = l.unknownAnswer(c, l.unknownName(c), c.Type())
	}
	return nil, err
}

const outsideResult = " from code from outside"

const handsMemory = "call that hands an interface with a pointer or slice in it to code from outside, which could change what it leads to"

// sharesMemory reports whether an interface in a value of type t can hold a
// pointer or a slice that the code itself put there. Such an interface has a
// record. That of an error matters only if the model has what the error holds.
func (p *Program) sharesMemory(t string) bool {
	r := p.Records[t]
	_, list := listElem(t)
	return r.Pointer || list || isSlice(t) || isMap(t) || slices.ContainsFunc(r.Fields, func(f Field) bool { return p.sharesMemory(f.Type) })
}

// hidesMemory reports whether a value of type t has an interface in it that can
// hold a pointer or a slice, which references cannot see.
func (p *Program) hidesMemory(t string) bool {
	seen := map[string]bool{}
	var visit func(t string) bool
	visit = func(t string) bool {
		if elem, ok := listElem(t); ok {
			return visit(elem)
		}
		if _, elem, ok := mapType(t); ok {
			return visit(elem)
		}
		if seen[t] {
			return false
		}
		seen[t] = true
		r := p.Records[t]
		if r.Variant {
			return p.sharesMemory(t)
		}
		return slices.ContainsFunc(p.fields(t), func(f Field) bool { return visit(f.Type) })
	}
	return visit(t)
}

// timeAnswer lowers a call that asks for the time. Go documents time.Since(t) as
// time.Now().Sub(t), and time.Until(t) as t.Sub(time.Now()).
func (l *lowering) timeAnswer(env bindings, c *ssa.Call, checks *[]*Expr) error {
	name := timeCall(c.Call.StaticCallee())
	if name == "" {
		return nil
	}
	if name == "Sleep" {
		l.asks("time.Sleep")
		return nil
	}
	if name == "Now" {
		now, err := l.unknownAnswer(c, "time.Now", c.Type())
		env[c] = now
		return err
	}
	arg := c.Call.Args[0]
	now, err := l.unknownAnswer(c, "time.Now", arg.Type())
	if err != nil {
		return err
	}
	t := l.value(env, arg)
	sub := l.f.Prog.LookupMethod(arg.Type(), c.Call.StaticCallee().Pkg.Pkg, "Sub")
	if t == nil || sub == nil {
		return l.unresolvedArgument(c)
	}
	e := &Expr{Type: l.typ(c.Type()), Args: []*Expr{now, t}}
	if name == "Until" {
		e.Args = []*Expr{t, now}
	}
	id, err := l.bindCallee(l.target(sub), false, false, nil, nil)
	if err != nil {
		return fmt.Errorf("%w: %w", l.fail(c, "unsupported callee"), err)
	}
	l.finishCall(e, id)
	l.renderSite(e, c.Pos())
	l.p.locations.checks[e] = l.site(c)
	*checks = append(*checks, e)
	env[c] = e
	return nil
}

// unknownHere reports whether l.f may call unknown code.
func (l *lowering) unknownHere() bool {
	return asksOutside(l.f, l.unknown)
}

func (l *lowering) nextCall() int {
	l.graph.calls++
	return l.graph.calls
}

// unknownAnswer makes the model of what a call returns. All its parts have the same key,
// which is the one in steady if the answer does not depend on the call.
func (l *lowering) unknownAnswer(c *ssa.Call, name string, t types.Type, steady ...*Expr) (*Expr, error) {
	holed := hasHoles(l.f.Prog)
	l.p.holed = l.p.holed || holed
	if !holed && (l.p.Writable || l.p.hasMemory() || l.store != nil) {
		return nil, l.fail(c, "call to code from outside in a function that writes a slice or takes several pointers")
	}
	if !slices.Contains(l.p.Unknown, name) {
		l.p.Unknown = append(l.p.Unknown, name)
		slices.Sort(l.p.Unknown)
	}
	// Until threadWorld, the number only keeps what a path knows about one call
	// apart from what it knows about the others.
	key := &Expr{Op: worldOp, Type: "string", ID: l.nextCall()}
	if timeCall(c.Call.StaticCallee()) != "" {
		l.stamp(key, c)
	}
	if holed {
		key.Args = []*Expr{{Op: "const", Type: "string"}} // threadWorld does not run.
	}
	if len(steady) != 0 {
		key = steady[0]
	}
	next := 0
	var part func(t string) *Expr
	part = func(t string) *Expr {
		if r, ok := l.p.Records[t]; ok {
			if r.Variant && t != errorRecord {
				return nil // Only an error can have any of its values.
			}
			e := &Expr{Op: "struct", Type: t}
			for i, f := range r.Fields {
				x := part(f.Type)
				if t == timeRecord && i < 2 && x != nil && (x.Op == answerOp || !holed) {
					x.Op = timePartOp
				}
				if x == nil {
					return nil
				}
				e.Args = append(e.Args, x)
			}
			return e
		}
		if !l.p.answerType(t) {
			return nil
		}
		next++
		return &Expr{Op: answerOp, Type: t, ID: next - 1, Value: name, Args: []*Expr{key}}
	}
	make := func(t types.Type) (*Expr, error) {
		e := part(l.argument(t))
		if e == nil || next > maxIRDepth {
			return nil, l.fail(c, fmt.Sprintf("result of type %s"+outsideResult, t)).because(errOutsideResult)
		}
		return e, nil
	}
	tuple, ok := t.(*types.Tuple)
	if !ok {
		return make(t)
	}
	all := &Expr{Op: answers, Type: "tuple"}
	for v := range tuple.Variables() {
		e, err := make(v.Type())
		if err != nil {
			return nil, err
		}
		all.Args = append(all.Args, e)
	}
	return all, nil
}

func isAnswer(e *Expr) bool { return e.Op == answerOp || e.Op == timePartOp }

// answerType reports whether one part of an answer can have type t.
func (p *Program) answerType(t string) bool {
	return carried(t) || t == errorFlag || isSequence(t) && p.answerElement(sequenceElem(t))
}

// answerElement reports whether unknown code can return a slice with elements of
// type t. Lean lets such an element be any value that goDomain allows.
func (p *Program) answerElement(t string) bool {
	r, ok := p.Records[t]
	if !ok {
		return p.answerType(t)
	}
	return !r.Variant && !r.Linked && !slices.ContainsFunc(r.Fields, func(f Field) bool { return !p.answerElement(f.Type) })
}

// trusted returns input x of a rule with each dependency in it known to be
// there. The report lists this assumption.
func (l *lowering) trusted(x *Expr) *Expr {
	if x.Type == dependencyFlag {
		l.p.NonNilInputs = true
		return &Expr{Op: "const", Type: dependencyFlag, Value: "true"}
	}
	r, ok := l.p.Records[x.Type]
	if !ok || r.Variant {
		return x
	}
	e := &Expr{Op: "struct", Type: x.Type}
	same := true
	for i := range r.Fields {
		field := l.field(x, i)
		part := l.trusted(field)
		same = same && part == field
		e.Args = append(e.Args, part)
	}
	if same {
		return x
	}
	return e
}

// threadWorld gives each call to unknown code its key, and passes the world on
// to the functions that need it. A key lists the call, and the calls and visits
// of a loop that led to it, each by a number that is unique in its function.
// Only the root starts with an empty world.
func (p *Program) threadWorld(root bool, done map[*Program]bool) error {
	if done[p] {
		return nil
	}
	done[p] = true
	needed := visitExpressions(p, func(e *Expr) bool { return e.Op == worldOp })
	for _, q := range p.Callees {
		if err := q.threadWorld(false, done); err != nil {
			return err
		}
		needed = needed || q.World != 0
	}
	if !needed || p.World != 0 {
		return nil
	}
	if p.Writable || p.hasMemory() || p.HasUnwind() || p.HasStorage() || p.Recursive || len(p.Blocks) != 0 || p.Step != nil && !p.genericLoop() {
		return fmt.Errorf("%s: call to code from outside in an unsupported context", p.Function)
	}
	base := &Expr{Op: "const", Type: "string"}
	p.World = worldStart
	if !root {
		p.World = worldInput
		base = &Expr{Op: "arg", Type: "string", ID: len(p.Inputs)}
		p.Inputs = append(p.Inputs, "string")
	}
	defer p.sortClock()
	w := worldThread{p: p, owner: map[*Expr]*Expr{}, number: 1}
	if p.Step != nil {
		w.slot = len(p.Slots)
		if p.WritableReceiver {
			w.slot--
		}
		p.Slots = slices.Insert(p.Slots, w.slot, "string")
	}
	for i := range p.ReceiverStores {
		if err := w.expr(p.ReceiverStores[i].Value, base); err != nil {
			return err
		}
	}
	if err := w.node(p.Entry, base); err != nil {
		return err
	}
	return w.node(p.Step, &Expr{Op: "slot", Type: "string", ID: w.slot})
}

type worldThread struct {
	p      *Program
	owner  map[*Expr]*Expr // the world of the part of the function with this expression
	slot   int
	number int
}

func (w *worldThread) node(n *Node, base *Expr) error {
	if n == nil {
		return nil
	}
	var all []*Expr
	all = append(all, n.Checks...)
	for _, state := range n.OnFailure {
		all = append(all, state...)
	}
	all = append(append(all, n.Cond), n.Values...)
	for _, s := range n.ReceiverStores {
		all = append(all, s.Value)
	}
	for _, e := range all {
		if err := w.expr(e, base); err != nil {
			return err
		}
	}
	if n.Kind == "next" {
		n.Values = slices.Insert(slices.Clone(n.Values), w.slot, &Expr{Op: worldOp, Type: "string", Args: []*Expr{base}})
	}
	if err := w.node(n.Yes, base); err != nil {
		return err
	}
	return w.node(n.No, base)
}

func (w *worldThread) expr(e, base *Expr) error {
	if e == nil {
		return nil
	}
	asks := e.Op == worldOp || e.Op == "call" && w.p.callee(e.ID).World == worldInput
	if first, ok := w.owner[e]; ok {
		if asks && first != base {
			return fmt.Errorf("%s: a loop reuses the answer of code from outside", w.p.Function)
		}
		if first == base {
			return nil
		}
	}
	_, seen := w.owner[e]
	w.owner[e] = base
	for _, a := range e.Args {
		if err := w.expr(a, base); err != nil {
			return err
		}
	}
	if seen {
		return nil
	}
	if e.Op == "slot" && e.ID >= w.slot && w.p.Step != nil {
		e.ID++
	}
	if !asks {
		return nil
	}
	key := e
	if e.Op == "call" {
		key = &Expr{Op: worldOp, Type: "string"}
		e.Args = append(slices.Clone(e.Args), key)
	}
	key.ID, key.Args = w.number, []*Expr{base}
	w.keyed(e, base, w.number)
	w.number++
	return nil
}

// worldPrefix is the part of a key that names one call. No number is a prefix of
// another, and 0 belongs to the visits of a loop.
func worldPrefix(id int) []uint64 {
	out := slices.Repeat([]uint64{255}, id/255)
	return append(out, uint64(id%255))
}

// validateWorld checks that two calls of one run can never have the same key.
func (b *bodyValidator) validateWorld() error {
	p := b.p
	if p.holed {
		return nil // No proof uses it.
	}
	if p.joined {
		return nil // Both parts are valid on their own.
	}
	asks := visitExpressions(p, func(e *Expr) bool { return e.Op == worldOp || isAnswer(e) && !steadyAnswer(e) })
	for _, q := range p.Callees {
		if q.World == worldStart {
			return fmt.Errorf("callee starts with a new world")
		}
		asks = asks || q.World != 0
	}
	if p.World < 0 || p.World > worldInput || asks != (p.World != 0) {
		return fmt.Errorf("inconsistent calls to code from outside")
	}
	if !asks {
		return nil
	}
	if p.Writable || p.hasMemory() || p.HasUnwind() || p.HasStorage() || p.Recursive || len(p.Blocks) != 0 || p.Step != nil && !p.genericLoop() {
		return fmt.Errorf("call to code from outside in an unsupported context")
	}
	entry := &Expr{Op: "const", Type: "string"}
	if p.World == worldInput {
		if len(p.Inputs) == 0 || p.Inputs[len(p.Inputs)-1] != "string" {
			return fmt.Errorf("missing world input")
		}
		entry = &Expr{Op: "arg", Type: "string", ID: len(p.Inputs) - 1}
	}
	slot := -1
	if p.Step != nil {
		slot = p.worldSlot()
		if slot < 0 || p.Slots[slot] != "string" {
			return fmt.Errorf("missing world slot")
		}
	}
	names := map[int]string{}
	var expr func(e, base *Expr) error
	// key checks a use of the world, which is for the call that who describes.
	key := func(e, base *Expr, who string) error {
		if e == nil || e.Op != worldOp || len(e.Args) != 1 || checkKey(e.Args[0]) != checkKey(base) {
			return fmt.Errorf("world used outside a call")
		}
		if (e.ID == 0) != (who == "") {
			return fmt.Errorf("invalid key of a call")
		}
		if other, ok := names[e.ID]; ok && other != who {
			return fmt.Errorf("two calls with the same key")
		}
		names[e.ID] = who
		return nil
	}
	expr = func(e, base *Expr) error {
		if e == nil {
			return nil
		}
		args := e.Args
		switch {
		case e.Op == worldOp:
			return fmt.Errorf("world used outside a call")
		case e.Op == "arg" && p.World == worldInput && e.ID == len(p.Inputs)-1, e.Op == "slot" && e.ID == slot:
			return fmt.Errorf("world read as a value")
		case isAnswer(e):
			if !slices.Contains(p.Unknown, e.Value) {
				return fmt.Errorf("answer of a call that is not listed")
			}
			if steadyAnswer(e) {
				args = e.Args[0].Args
				break
			}
			return key(e.Args[0], base, "answer "+e.Value)
		case e.Op == "call" && p.callee(e.ID).World == worldInput:
			args = e.Args[:len(e.Args)-1]
			who := fmt.Sprintf("call %d at %d %s", e.ID, e.Site, checkKey(&Expr{Args: args}))
			if err := key(e.Args[len(e.Args)-1], base, who); err != nil {
				return err
			}
		}
		for _, a := range args {
			if err := expr(a, base); err != nil {
				return err
			}
		}
		return nil
	}
	var node func(n *Node, base *Expr) error
	node = func(n *Node, base *Expr) error {
		if n == nil {
			return nil
		}
		all := append(slices.Clone(n.Checks), n.Cond)
		for i, e := range n.Values {
			if n.Kind == "next" && i == slot {
				if err := key(e, base, ""); err != nil {
					return err
				}
				continue
			}
			all = append(all, e)
		}
		for _, s := range n.ReceiverStores {
			all = append(all, s.Value)
		}
		for _, e := range all {
			if err := expr(e, base); err != nil {
				return err
			}
		}
		if err := node(n.Yes, base); err != nil {
			return err
		}
		return node(n.No, base)
	}
	for _, s := range p.ReceiverStores {
		if err := expr(s.Value, entry); err != nil {
			return err
		}
	}
	if err := node(p.Entry, entry); err != nil {
		return err
	}
	return node(p.Step, &Expr{Op: "slot", Type: "string", ID: slot})
}

// worldSlot is the slot in which a loop keeps its world. The receiver of a
// writing method stays last.
func (p *Program) worldSlot() int {
	if p.WritableReceiver {
		return len(p.Slots) - 2
	}
	return len(p.Slots) - 1
}

// UnknownCalls names the calls to unknown code in the call graph of p, sorted.
func (p *Program) UnknownCalls() []string {
	names := map[string]bool{}
	var visit func(*Program)
	visit = func(q *Program) {
		for _, name := range q.Unknown {
			names[name] = true
		}
		for _, c := range q.Callees {
			visit(c)
		}
	}
	visit(p)
	return slices.Sorted(maps.Keys(names))
}

// answerTerm renders a key or an answer. w is the term of its argument.
func (v *view) answerTerm(e *Expr, w string) string {
	if e.Op == worldOp {
		return worldTerm(e.ID, w)
	}
	if e.Op == timePartOp && v.p.timeAnswers {
		first, field := e.ID, v.records[timeRecord].projections[0]
		if e.Type == "int64" {
			first, field = first-1, v.records[timeRecord].projections[1]
		}
		return par(fmt.Sprintf("Vergo.Time.answer %s %d", w, first)) + "." + field
	}
	if isSequence(e.Type) {
		return v.answerList(e, w)
	}
	name := "Vergo.answerBits " + fmt.Sprint(max(unsignedWidth(e.Type, v.p.Bits), floatWidth(e.Type)))
	switch {
	case e.Type == "string":
		name = "Vergo.answerText"
	case e.Type == "bool", e.Type == errorFlag, e.Type == dependencyFlag:
		name = "Vergo.answerBool"
	case signedWidth(e.Type, v.p.Bits) != 0:
		name = fmt.Sprintf("Vergo.answerInt%d", signedWidth(e.Type, v.p.Bits))
	}
	return par(fmt.Sprintf("%s %s %d", name, w, e.ID))
}

// answerList renders a slice from unknown code. It can have any length that an int
// can hold, and any elements. The last two arguments of Vergo.answerList say so.
func (v *view) answerList(e *Expr, w string) string {
	list := v.values[e.Type]
	domain := "True"
	if facts := GoDomain("x", *list.Element, 1); len(facts) != 0 {
		domain = strings.Join(facts, " ∧ ")
		if len(facts) > 1 {
			domain = "(" + strings.Join(facts, ") ∧ (") + ")"
		}
	}
	return par(fmt.Sprintf("Vergo.answerList %s (fun x : %s => %s) %s %d", list.Max, list.Element.LeanType, domain, w, e.ID))
}

// moreTelling returns the error that says more about why f has no model: other
// is from the attempt that gives calls to unknown code a model.
func moreTelling(f *ssa.Function, err, other error) error {
	copied := false
	for c := range unknownCallSites(f) {
		if _, parameter := c.Call.Value.(*ssa.Parameter); parameter && !c.Call.IsInvoke() && c.Parent() != f {
			continue // The function can be a known one.
		}
		if parseFloatCall(c.Call.StaticCallee()) {
			// The first attempt reaches unsafe code inside strconv. The
			// second explains the unsupported width or use of the result.
			return other
		}
		if ranges(c) {
			continue // The code around it says why the iterator has no model.
		}
		if why := refusedExchange(c, types.Unalias); why != nil {
			if errors.Is(other, *why) {
				return other // It also names the calls that lead there.
			}
			if why.copied {
				copied = true // The copy that other is about has something else there.
				continue
			}
			return (&lowering{f: c.Parent()}).fail(c, why.Error()).because(*why)
		}
	}
	var a, b *instructionError
	if copied || errors.Is(err, errOpenInterface) || errors.Is(other, errHandsMemory) || saysHandedOver(other) || laterLine(err, other) || !errors.As(err, &a) && errors.As(other, &b) {
		return other
	}
	return err
}

// ranges reports whether c runs an iterator for a loop.
func ranges(c *ssa.Call) bool {
	return slices.ContainsFunc(c.Call.Args, func(a ssa.Value) bool {
		if closure, ok := a.(*ssa.MakeClosure); ok {
			a = closure.Fn
		}
		f, ok := a.(*ssa.Function)
		return ok && strings.HasPrefix(f.Synthetic, "range-over-func")
	})
}

const functionPart = "a function"

type exchangeFailure struct {
	result bool
	what   string
	copied bool
}

func (e exchangeFailure) Error() string {
	if e.result {
		return "call that gets " + e.what + " from code from outside"
	}
	return "call that hands " + e.what + " to code from outside, which could change what it leads to"
}

// refusedExchange says what a call to unknown code hands over, or gets, that has
// no model. A type parameter for which resolve has no type can be anything.
func refusedExchange(c *ssa.Call, resolve func(types.Type) types.Type) *exchangeFailure {
	if logMethod(c.Call.StaticCallee()) {
		return nil // See logProblem.
	}
	for _, a := range c.Call.Args {
		t := resolve(a.Type())
		if _, parameter := t.(*types.TypeParam); parameter || isFunctionType(t) && !madeFunction(a) || onlyValues(a) {
			continue
		}
		if why := handedOver(t); why != "" {
			return &exchangeFailure{what: why, copied: why == functionPart}
		}
	}
	for v := range c.Call.Signature().Results().Variables() {
		what := ""
		actual := resolve(v.Type())
		if _, parameter := actual.(*types.TypeParam); parameter {
			continue
		}
		switch t := actual.Underlying().(type) {
		case *types.Map:
			what = "a map"
		case *types.Interface:
			if t.NumMethods() == 0 {
				what = "an interface without methods"
			}
		case *types.Chan:
			what = "a channel"
		case *types.Pointer:
			if _, ok := t.Elem().Underlying().(*types.Struct); !ok {
				what = "a pointer"
			}
		}
		if what != "" {
			_, channel := actual.Underlying().(*types.Chan)
			return &exchangeFailure{result: true, what: what, copied: channel}
		}
	}
	return nil
}

// madeFunction reports whether the checked code itself has the code of v, or v
// is nil. Any other function comes from somewhere else, and lowering finds out
// where.
func madeFunction(v ssa.Value) bool {
	switch v := v.(type) {
	case *ssa.MakeClosure, *ssa.Const:
		return true
	case *ssa.Function:
		return timeCall(v) != "Now"
	case *ssa.ChangeType:
		return madeFunction(v.X)
	}
	return false
}

// OnlyForRules returns an error if a root calls unknown code or compares a list
// with nil. The comparisons with compiled Go cannot make such lists yet.
//
// The model of a function that calls unknown code describes one run, in which the
// first call has the same key each time. A statement in Lean about two runs could
// then say that this call returns the same thing in both. A rule in Go is one run
// itself, so it has no such statement.
func OnlyForRules(roots []*Program) error {
	for _, p := range roots {
		if calls := p.UnknownCalls(); len(calls) != 0 {
			names, _, _ := calledNames(calls)
			names = append(names, steadyNames(calls)...)
			names = append(names, slices.DeleteFunc(calls, func(c string) bool { return !isRandom(c) && c != parseFloatName })...)
			return fmt.Errorf("%s calls code that Vergo does not know: %s. Write a RuleXxx function about it in Go instead, because a Lean contract cannot say yet what such a call returns", p.Function, strings.Join(names, ", "))
		}
		if p.hasNilPairs() {
			return fmt.Errorf("%s compares a slice or a map with nil. Write a RuleXxx function about it in Go instead, because a Lean contract does not support that yet", p.Function)
		}
	}
	return nil
}

// UnknownCallsNote is what the report says about calls to unknown code in r and
// its callees. It is empty if there are none.
func (r RenderInterface) UnknownCallsNote() string {
	return unknownCallsNote(unknownCallsOf([]RenderInterface{r}))
}

func unknownCallsNote(calls []string, inputs bool) string {
	text := unknownCallsAssumption(calls, inputs)
	if slices.ContainsFunc(calls, isRandom) {
		text = strings.TrimSpace(text + " " + RandomNumbersAssumption)
	}
	if slices.Contains(calls, parseFloatName) {
		text = strings.TrimSpace(text + " " + ParseFloatAssumption)
	}
	return text
}

// unknownCallsOf reads the calls from rendered interfaces, so that a receipt
// cannot lose them independently of the IR.
func unknownCallsOf(roots []RenderInterface) (calls []string, inputs bool) {
	for _, r := range roots {
		more, some := unknownCallsOf(r.Callees)
		calls, inputs = append(append(calls, r.UnknownCalls...), more...), inputs || some || r.NonNilInputs
	}
	slices.Sort(calls)
	return slices.Compact(calls), inputs
}

// outsideStructs returns the keys of the structs that unknown code returns to f
// and the functions that f calls, also inside another struct or behind a pointer.
func outsideStructs(f *ssa.Function) map[string]bool {
	keys := map[string]bool{}
	var visit func(types.Type)
	visit = func(t types.Type) {
		t = types.Unalias(t)
		if ptr, ok := t.(*types.Pointer); ok {
			t = types.Unalias(ptr.Elem())
		}
		st, ok := t.Underlying().(*types.Struct)
		if !ok || isTime(t) || zoneHandle(t) || keys[recordKey(t)] {
			return
		}
		keys[recordKey(t)] = true
		for f := range st.Fields() {
			visit(f.Type())
		}
	}
	for _, t := range answerStructs(f) {
		visit(t)
	}
	return keys
}
