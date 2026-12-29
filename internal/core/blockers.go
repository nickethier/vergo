package core

import (
	"cmp"
	"fmt"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
)

// Fix names one compiler change that would lift a blocker. Most fixes are a
// language feature and use its ID. The rest split features whose cases need
// separate work, such as the ways a method receiver can be rejected.
type Fix string

const (
	// fixPointerValue is FeaturePointer for a pointer that could be a value.
	fixPointerValue Fix = "pointer.value"
	// fixInterfaceValue is FeatureInterface for an interface that could be one.
	fixInterfaceValue Fix = "interface.value"
	// fixErrorValue is FeatureError for an error that could be one.
	fixErrorValue       Fix = "error.value"
	FixUnselectable     Fix = "decl.unselectable"
	FixUntagged         Fix = "untagged"
	FixReceiverShape    Fix = "receiver.shape"
	FixGenericType      Fix = "type.generic"
	FixCallback         Fix = "func.callback"
	FixExternalCall     Fix = "call.external"
	FixErrorConstructor Fix = "call.error_constructor"
)

var fixTitles = map[Fix]string{
	FixUnselectable:     "init functions and blank declarations, which nothing can call",
	FixUntagged:         "Other compiler limits",
	FixReceiverShape:    "Pointer receivers passed to other functions",
	FixGenericType:      "Generic receivers and types",
	FixCallback:         "Callback parameters",
	FixExternalCall:     "Calls into other modules or the standard library",
	FixErrorConstructor: "Building errors with fmt.Errorf",
}

// FixTitle describes a fix for reports.
func FixTitle(f Fix) string {
	if title := fixTitles[f]; title != "" {
		return title
	}
	for _, info := range features {
		if string(info.ID) == string(f) {
			return info.Title
		}
	}
	return string(f)
}

// Blocker is one reason a function cannot be translated.
type Blocker struct {
	Fix      Fix       `json:"fix"`
	Message  string    `json:"message"`
	Location *Location `json:"location,omitempty"`
	// Via names the callee that contains the blocker, if it is not in the
	// scanned function itself.
	Via string `json:"via,omitempty"`
	// Source is "compiler" for a blocker that only the compiler reported,
	// "audit" for one that only the audit below found, and "both".
	Source string `json:"source"`
	// Alone is set if the compiler looked at the function apart from the calls
	// that lead to it, which another blocker had stopped. With the arguments of
	// those calls the function might have a model.
	Alone bool `json:"alone,omitempty"`
	// value says that only a pointer to a struct is missing. A call graph that
	// never writes through one can treat it as a value.
	value bool
}

const (
	sourceCompiler = "compiler"
	sourceAudit    = "audit"
	sourceBoth     = "both"
)

// auditor lists the blockers of functions that the compiler rejects. The
// compiler stops at its first one. The auditor instead checks each part of the
// signature and each instruction on its own, here and in every function the
// body calls in the same module.
//
// The list is an estimate. Many constructs are accepted only in certain
// combinations. The auditor gives most of those the benefit of the doubt, so a
// function can still be rejected once everything listed is fixed. It reports
// a few, such as maps and recursion, whenever the compiler rejects the function
// that uses them. It never decides whether a function is accepted.
type auditor struct {
	dir   string
	sizes types.Sizes
	local map[*types.Package]bool
	own   map[*ssa.Function]*functionAudit
	clean map[*ssa.Function]bool
	known *errorSources
	graph *graph // what the compiler knows about error construction
}

type functionAudit struct {
	blockers []Blocker
	calls    []auditCall
	writes   bool // stores through a pointer
}

type auditCall struct {
	callee *ssa.Function
	pos    *Location
}

// newAuditor builds every SSA body up front, because the audit follows calls
// into other packages.
func newAuditor(dir string, prog *ssa.Program, ps []*packages.Package) *auditor {
	// A build that panics can leave work that a later package waits for without
	// end. A fixed order makes that repeatable, and no benchmark module waits in
	// this one. Sorted the other way, the scan of Masterminds/semver hangs.
	all := prog.AllPackages()
	slices.SortFunc(all, func(x, y *ssa.Package) int { return cmp.Compare(y.Pkg.Path(), x.Pkg.Path()) })
	for _, p := range all {
		buildPackage(p)
	}
	a := &auditor{dir: dir, local: map[*types.Package]bool{}, own: map[*ssa.Function]*functionAudit{}, clean: map[*ssa.Function]bool{}}
	for _, p := range ps {
		a.local[p.Types] = true
		a.sizes = p.TypesSizes
	}
	a.graph = newGraph(prog, a.sizes)
	a.known = sourcesOf(ps, packageConfig(dir))
	packages.Visit(ps, nil, func(p *packages.Package) {
		if p.Module != nil && p.Module.Main {
			a.local[p.Types] = true
		}
	})
	return a
}

// buildPackage tolerates a panic in the SSA builder. Building packages one at a
// time can give a generic function the signature of an identical method, and
// golang.org/x/tools v0.50.0 then dereferences the missing receiver. Functions
// left without a body count as unsupported.
func buildPackage(p *ssa.Package) {
	defer func() { _ = recover() }()
	p.Build()
}

// symbol returns every blocker of a rejected symbol, the audited ones in
// source order. The compiler's own first blocker is included even when the
// audit has no matching entry.
func (a *auditor) symbol(f *ssa.Function, s *DiscoveredSymbol) []Blocker {
	first := Blocker{Fix: Fix(cmp.Or(string(s.Blocker.Feature), string(FixUntagged))), Message: s.Blocker.Message, Location: s.Blocker.Location, Source: sourceCompiler}
	if s.Blocker.Code == "unselectable_declaration" {
		first.Fix = FixUnselectable
		return []Blocker{first}
	}
	if f == nil {
		return []Blocker{first}
	}
	list := a.reachable(f)
	if s.FailedStage != "signature" || len(list) == 0 {
		return withCompiler(list, first)
	}
	return list
}

// withCompiler adds a blocker that the compiler reported, unless the audit
// already explains it.
func withCompiler(list []Blocker, b Blocker) []Blocker {
	for i := range list {
		if list[i].Fix == b.Fix {
			list[i].Source = sourceBoth
			return list
		}
	}
	// A rejected call is explained by the blockers found in its callee, and a
	// rejected method by the more specific receiver fixes.
	explained := func(x Blocker) bool {
		switch b.Fix {
		case Fix(FeatureCall), Fix(FeatureVariadic), Fix(FeatureGeneric):
			return x.Via != "" || x.Fix == FixExternalCall || x.Fix == FixErrorConstructor || x.Fix == Fix(FeatureVariadic)
		case Fix(FeatureMethod):
			return x.Via != "" || x.Fix == FixExternalCall || strings.HasPrefix(string(x.Fix), "receiver.")
		case Fix(FeatureClosure):
			return x.Fix == FixCallback
		case FixUntagged:
			return strings.HasPrefix(string(x.Fix), "receiver.")
		}
		return false
	}
	if slices.ContainsFunc(list, explained) {
		return list
	}
	return append([]Blocker{b}, list...)
}

// reachable collects the blockers of f and of every function it calls in the
// same module.
func (a *auditor) reachable(f *ssa.Function) []Blocker {
	var list []Blocker
	type key struct {
		fix          Fix
		message, via string
	}
	seen := map[key]bool{}
	add := func(b Blocker) {
		b.Source = sourceAudit
		k := key{b.Fix, b.Message, b.Via}
		if !seen[k] {
			seen[k] = true
			list = append(list, b)
		}
	}
	writes := false
	visited := map[*ssa.Function]bool{}
	active := map[*ssa.Function]bool{}
	var visit func(*ssa.Function)
	visit = func(g *ssa.Function) {
		visited[g], active[g] = true, true
		defer delete(active, g)
		via := ""
		if g != f {
			via = g.String()
		}
		audit := a.function(g)
		writes = writes || audit.writes
		for _, b := range audit.blockers {
			b.Via = via
			add(b)
		}
		for _, c := range audit.calls {
			switch {
			case active[c.callee]:
				add(Blocker{Fix: Fix(FeatureRecursion), Message: "recursive call to " + c.callee.String(), Location: c.pos, Via: via})
			case visited[c.callee]:
			case c.callee.Pkg != nil && a.local[c.callee.Pkg.Pkg]:
				visit(c.callee)
			case !a.externalClean(c.callee):
				add(Blocker{Fix: FixExternalCall, Message: "call to " + c.callee.String(), Location: c.pos, Via: via})
			}
		}
	}
	visit(f)
	if !writes {
		list = slices.DeleteFunc(list, func(b Blocker) bool { return b.value })
	}
	return list
}

// externalClean reports whether nothing reachable from an external callee has
// a blocker.
func (a *auditor) externalClean(f *ssa.Function) bool {
	if clean, ok := a.clean[f]; ok {
		return clean
	}
	seen := map[*ssa.Function]bool{f: true}
	queue := []*ssa.Function{f}
	clean := true
	for len(queue) > 0 && clean {
		g := queue[0]
		queue = queue[1:]
		audit := a.function(g)
		if len(audit.blockers) != 0 {
			clean = false
		}
		for _, c := range audit.calls {
			if known, ok := a.clean[c.callee]; ok && !known {
				clean = false
			}
			if !seen[c.callee] {
				seen[c.callee] = true
				queue = append(queue, c.callee)
			}
		}
	}
	a.clean[f] = clean
	return clean
}

type bodyAudit struct {
	*auditor
	*functionAudit
	l lowering
	f *ssa.Function
	// The specialized frontends accept slice, map and defer operations that
	// ordinary lowering rejects.
	root entryBoundary
	recv *ssa.Parameter
	// skips holds the structs of a function whose unsupported fields matter
	// only to the instructions that use them.
	skips *skipSet
}

func (a *auditor) function(f *ssa.Function) *functionAudit {
	if done := a.own[f]; done != nil {
		return done
	}
	out := &functionAudit{}
	a.own[f] = out
	for _, b := range f.Blocks {
		for _, i := range b.Instrs {
			store, ok := i.(*ssa.Store)
			out.writes = out.writes || ok && !inLocal(store.Addr)
		}
	}
	if a.accepts(f) {
		return out
	}
	a.inspect(f, out)
	return out
}

// accepts asks the compiler about a function on its own.
func (a *auditor) accepts(f *ssa.Function) bool {
	if f.Pkg == nil {
		return false
	}
	prog, err := lowerNext(a.known, f, a.sizes)
	if err == nil {
		_, err = Render(prog, "auto")
	}
	return err == nil
}

// inspect audits the parts of f one by one.
func (a *auditor) inspect(f *ssa.Function, out *functionAudit) {
	if f.Pkg != nil {
		buildBody(f)
	}
	b := bodyAudit{auditor: a, functionAudit: out, l: lowering{p: &Program{}, f: f}, f: f}
	b.defaults(f.Signature.TypeParams())
	b.defaults(f.Signature.RecvTypeParams())
	if f.Signature.TypeParams().Len() == 0 {
		b.root = b.l.entryBoundary(f.Signature)
	}
	if f.Signature.Recv() != nil && len(f.Params) > 0 {
		b.recv = f.Params[0]
	} else {
		b.skips = rootSkips(f, fieldRules{maps: true})
	}
	b.l.errorf = a.graph.errorfCalls(f, b.l.resolve)
	b.signature()
	if len(f.Blocks) == 0 {
		b.add(Fix(FeatureNoBody), f.Pos(), "%s has no Go body", f.Name())
		return
	}
	for _, block := range f.Blocks {
		for _, i := range block.Instrs {
			b.instruction(i)
		}
	}
	b.receiverShape()
}

// defaults maps type parameters to the types scan tries by default, or to the
// type their constraint requires.
func (b *bodyAudit) defaults(params *types.TypeParamList) {
	if params.Len() == 0 {
		return
	}
	if b.l.types == nil {
		b.l.types = map[types.Type]types.Type{}
	}
	for p := range params.TypeParams() {
		var actual types.Type = types.Typ[types.Uint64]
		if constraint, ok := p.Constraint().Underlying().(*types.Interface); ok {
			for i := range constraint.NumEmbeddeds() {
				t := constraint.EmbeddedType(i)
				if union, ok := t.(*types.Union); ok && union.Len() == 1 {
					t = union.Term(0).Type()
				}
				if _, ok := t.Underlying().(*types.Slice); ok {
					actual = types.NewSlice(types.Typ[types.Uint64])
				}
			}
		}
		b.l.types[p] = actual
	}
}

func (b *bodyAudit) add(fix Fix, pos token.Pos, format string, args ...any) {
	value := fix == fixPointerValue || fix == fixInterfaceValue || fix == fixErrorValue || fix == FixReceiverShape
	switch fix {
	case fixPointerValue:
		fix = Fix(FeaturePointer)
	case fixInterfaceValue:
		fix = Fix(FeatureInterface)
	case fixErrorValue:
		fix = Fix(FeatureError)
	}
	if !pos.IsValid() {
		pos = b.f.Pos()
	}
	message := fmt.Sprintf(format, args...)
	if slices.ContainsFunc(b.blockers, func(x Blocker) bool { return x.Fix == fix && x.Message == message }) {
		return
	}
	b.blockers = append(b.blockers, Blocker{Fix: fix, Message: message, Location: discoveryLocation(b.dir, b.f.Prog.Fset.PositionFor(pos, false), "instruction"), value: value})
}

// pointerFix names what a pointer of type t needs.
func pointerFix(t types.Type) Fix {
	if valuePointer(t) != nil {
		return fixPointerValue
	}
	return Fix(FeaturePointer)
}

// interfaceFix names what an interface of type t needs.
func interfaceFix(t types.Type) Fix {
	if variantKey(t) != "" {
		return fixInterfaceValue
	}
	return Fix(FeatureInterface)
}

func (b *bodyAudit) addType(t types.Type, pos token.Pos, format string, args ...any) {
	for _, fix := range b.typeFixes(t) {
		b.add(fix, pos, format, args...)
	}
}

// addValue reports the type of a result or a computed value. Those can be
// errors where parameters, fields and collection elements cannot.
func (b *bodyAudit) addValue(t types.Type, pos token.Pos, format string, args ...any) {
	if !isError(b.l.resolve(t)) {
		b.addType(b.inputType(t), pos, format, args...)
	}
}

// inputType looks through a slice that no struct field can have, because its
// elements then decide what is missing.
func (b *bodyAudit) inputType(t types.Type) types.Type {
	if s, ok := t.Underlying().(*types.Slice); ok {
		_, function := s.Elem().Underlying().(*types.Signature)
		if function || isList(b.l.argument(t)) || variantKey(s.Elem()) != "" {
			return s.Elem()
		}
	}
	if m, ok := t.Underlying().(*types.Map); ok && isMap(b.l.argument(t)) {
		return m.Elem()
	}
	return t
}

// typeFixes names what is missing before a value of type t can be modeled. A
// struct needs its fields and a collection its elements, but a pointer needs
// only pointer support, because the pointee may be used in part.
func (b *bodyAudit) typeFixes(t types.Type) []Fix {
	var fixes []Fix
	add := func(f Fix) {
		if !slices.Contains(fixes, f) {
			fixes = append(fixes, f)
		}
	}
	seen := map[types.Type]bool{}
	var visit func(types.Type)
	visit = func(t types.Type) {
		t = b.l.resolve(t)
		if _, ok := t.(*types.TypeParam); ok || seen[t] {
			return
		}
		seen[t] = true
		if isError(t) {
			add(fixErrorValue)
			return
		}
		if b.l.typ(t) != "" {
			// The compiler rejects an error field only after lowering.
			if st, ok := t.Underlying().(*types.Struct); ok {
				for field := range st.Fields() {
					visit(field.Type())
				}
			}
			return
		}
		if named, ok := t.(*types.Named); ok && named.TypeArgs().Len() > 0 {
			add(FixGenericType)
		}
		switch u := t.Underlying().(type) {
		case *types.Slice:
			b.elements(u.Elem(), FeatureSlice, add, visit)
		case *types.Array:
			b.elements(u.Elem(), FeatureArray, add, visit)
		case *types.Struct:
			before := len(fixes)
			for field := range u.Fields() {
				visit(field.Type())
			}
			if len(fixes) == before {
				add(Fix(FeatureStruct))
			}
		case *types.Signature:
			add(Fix(FeatureClosure))
		case *types.Pointer:
			add(pointerFix(t))
			if named, ok := types.Unalias(u.Elem()).(*types.Named); ok && named.TypeArgs().Len() > 0 {
				add(FixGenericType)
			}
		default:
			if f := typeFeature(t); f == FeatureInterface {
				add(interfaceFix(t))
			} else if f != "" {
				add(Fix(f))
			}
		}
	}
	visit(t)
	return fixes
}

func (b *bodyAudit) elements(elem types.Type, container Feature, add func(Fix), visit func(types.Type)) {
	if f := typeFeature(b.l.resolve(elem)); f != FeatureComplex {
		add(Fix(container))
	}
	visit(elem)
}

func (b *bodyAudit) signature() {
	sig := b.f.Signature
	if recv := sig.Recv(); recv != nil {
		b.receiver(recv)
	}
	if b.root != (entryBoundary{}) && b.root.mapResult == nil {
		return
	}
	for v := range sig.Params().Variables() {
		if _, ok := v.Type().Underlying().(*types.Signature); ok {
			b.add(FixCallback, v.Pos(), "callback argument %s", v.Type())
			continue
		}
		if b.skips.covers(v.Type()) {
			continue // Instructions report the fields when they use them.
		}
		b.addType(b.inputType(v.Type()), v.Pos(), "argument of type %s", v.Type())
	}
	for i := range sig.Results().Len() {
		v := sig.Results().At(i)
		if returnsReceiver(b.f) && writesReceiver(b.f) {
			continue
		}
		if ok, _ := returnsNew(b.f, i); ok {
			b.addType(structPointer(v.Type()), v.Pos(), "result of type %s", v.Type())
			continue
		}
		b.addValue(v.Type(), v.Pos(), "result of type %s", v.Type())
	}
}

func (b *bodyAudit) receiver(recv *types.Var) {
	t := b.l.resolve(recv.Type())
	ptr, pointer := t.(*types.Pointer)
	if pointer {
		t = b.l.resolve(ptr.Elem())
	}
	named, ok := t.(*types.Named)
	if !ok {
		return
	}
	switch named.Underlying().(type) {
	case *types.Struct:
		// Unsupported fields matter only to the instructions that use them.
	default:
		b.addType(b.inputType(named), recv.Pos(), "receiver of type %s", recv.Type())
		if _, err := pointerReceiver(recv.Type()); pointer && err != nil {
			b.add(Fix(FeaturePointer), recv.Pos(), "pointer receiver %s to a type that has no model there", recv.Type())
		}
	}
}

// addField reports what an instruction needs before it can touch a field.
func (b *bodyAudit) addField(field *types.Var, pos token.Pos) {
	b.addType(field.Type(), pos, "field %s of type %s", field.Name(), field.Type())
}

// touchedField returns the struct field an instruction reads, writes or takes
// the address of. Selecting a nested field touches only the innermost one.
func touchedField(i ssa.Instruction) *types.Var {
	switch v := i.(type) {
	case *ssa.Field:
		return v.X.Type().Underlying().(*types.Struct).Field(v.Field)
	case *ssa.FieldAddr:
		field := derefType(v.X.Type()).Underlying().(*types.Struct).Field(v.Field)
		if _, ok := field.Type().Underlying().(*types.Struct); ok && v.Referrers() != nil {
			for _, ref := range *v.Referrers() {
				if _, nested := ref.(*ssa.FieldAddr); !nested {
					return field
				}
			}
			return nil
		}
		return field
	}
	return nil
}

func (b *bodyAudit) instruction(i ssa.Instruction) {
	if b.l.errorf.parts[i] != nil && (b.l.formats(i) != nil || b.l.hasText(i)) {
		return
	}
	special := b.root != (entryBoundary{})
	switch v := i.(type) {
	case *ssa.DebugRef, *ssa.RunDefers, *ssa.If, *ssa.Jump, *ssa.Return:
		return
	case *ssa.Go:
		b.add(Fix(FeatureGo), v.Pos(), "go statement")
	case *ssa.Select:
		b.add(Fix(FeatureSelect), v.Pos(), "select statement")
		return
	case *ssa.Send:
		b.add(Fix(FeatureChanOps), v.Pos(), "channel send")
	case *ssa.Defer:
		if !b.root.unwind {
			b.add(Fix(FeatureDefer), v.Pos(), "defer statement")
		}
	case *ssa.Panic:
		// The value is reported where it is made.
		switch v.X.(type) {
		case *ssa.MakeInterface, *ssa.ChangeInterface, *ssa.Const:
			return
		}
		if !b.root.unwind {
			b.add(Fix(FeaturePanic), v.Pos(), "panic with a value that has no model")
		}
	case *ssa.Alloc:
		b.alloc(v)
		return
	case *ssa.FieldAddr:
		b.fieldAddr(v)
		return
	case *ssa.Field:
		if field := touchedField(v); field != nil {
			b.addField(field, v.Pos())
		}
		return
	case *ssa.IndexAddr:
		if g, ok := v.X.(*ssa.Global); ok {
			if d, _ := b.graph.variable(g); d == nil {
				b.add(Fix(FeatureGlobal), v.Pos(), "use of package variable %s", g.Name())
			}
			return
		}
		t := derefType(v.X.Type())
		elems := b.inputType(t)
		if a, ok := v.X.(*ssa.Alloc); ok && literalArray(a) != nil {
			elems = t.Underlying().(*types.Array).Elem() // The array becomes a slice.
		}
		b.addType(elems, v.Pos(), "element of %s", t)
		return
	case *ssa.Store:
		if g, ok := v.Addr.(*ssa.Global); ok {
			b.add(Fix(FeatureGlobal), v.Pos(), "write to package variable %s", g.Name())
		} else if _, ok := v.Addr.(ssa.Instruction); !ok && v.Addr != b.recv && b.root.records.elem == nil {
			b.add(Fix(FeaturePointer), v.Pos(), "write through %s", v.Addr.Name())
		}
		return
	case *ssa.ChangeInterface:
		if panicOnly(v) && isError(v.X.Type()) {
			return
		}
	case *ssa.MakeInterface:
		if panicOnly(v) || variadicPlumbing(v) {
			return
		}
		b.addType(v.Type(), v.Pos(), "conversion to %s", v.Type())
		return
	case *ssa.MakeClosure:
		if !b.root.unwind {
			b.add(Fix(FeatureClosure), v.Pos(), "function literal")
		}
		return
	case *ssa.Slice:
		if a, ok := v.X.(*ssa.Alloc); ok && (a.Comment == "varargs" || a.Comment == "slicelit" || a.Comment == "makeslice" && !b.writes() || b.byteArray(a)) {
			return
		}
		if t := b.l.argument(v.X.Type()); t != "string" && !special && (b.writes() || !isSequence(t) || v.Max != nil) {
			b.add(Fix(FeatureSliceExpr), v.Pos(), "slice expression on %s", v.X.Type())
		}
	case *ssa.MakeSlice:
		if !special && b.writes() {
			b.add(Fix(FeatureSlice), v.Pos(), "make of %s", v.Type())
		}
	case *ssa.MakeMap:
		if !special && !b.ownMap(v) {
			b.add(Fix(FeatureMap), v.Pos(), "map literal or make of %s", v.Type())
		}
		return
	case *ssa.MapUpdate:
		if !special && !b.ownMap(v.Map) {
			b.add(Fix(FeatureMap), v.Pos(), "write to %s", v.Map.Type())
		}
		return
	case *ssa.Lookup:
		if _, ok := v.X.Type().Underlying().(*types.Map); ok && !special && b.inputType(v.X.Type()) == v.X.Type() && b.graph.choice(v.X) == nil {
			b.add(Fix(FeatureMap), v.Pos(), "read of %s", v.X.Type())
		}
	case *ssa.Range:
		if f := rangeFeature(v.X.Type()); f == FeatureRangeMap && !special && !rangesOver(v) {
			b.add(Fix(f), v.Pos(), "range over %s", v.X.Type())
		}
		return
	case *ssa.Next:
		return
	case *ssa.TypeAssert:
		fix := Fix(FeatureInterface)
		if !types.IsInterface(v.AssertedType) {
			fix = interfaceFix(b.l.resolve(v.X.Type()))
		}
		b.add(fix, v.Pos(), "type assertion to %s", v.AssertedType)
	case *ssa.UnOp:
		if v.Op == token.ARROW {
			b.add(Fix(FeatureChanOps), v.Pos(), "channel receive")
		}
		if g, ok := v.X.(*ssa.Global); ok && v.Op == token.MUL && b.l.zoneRead(v) == nil {
			if d, _ := b.graph.variable(g); d == nil {
				b.add(Fix(FeatureGlobal), v.Pos(), "read of package variable %s", g.Name())
			}
		}
		if v.Op == token.MUL && v.X == b.recv && b.recv != nil {
			return // Instructions report the receiver's fields when they use them.
		}
		if v.Op == token.MUL && b.skips.covers(v.Type()) {
			return
		}
	case *ssa.Phi:
		loop := slices.ContainsFunc(v.Block().Preds, v.Block().Dominates)
		if loop && isError(b.l.resolve(v.Type())) {
			b.add(fixErrorValue, v.Pos(), "error kept across loop iterations")
		}
	case *ssa.BinOp:
		b.binary(v)
	case *ssa.Convert:
		b.convert(v)
	case *ssa.Call:
		b.call(v)
	}
	if c, ok := i.(ssa.CallInstruction); ok {
		if _, call := i.(*ssa.Call); !call {
			b.functionValues(i, c.Common())
			return
		}
	} else {
		b.functionValues(i, nil)
	}
	if v, ok := i.(ssa.Value); ok && !special {
		if newStruct(v) {
			b.addType(structPointer(v.Type()), i.Pos(), "value of type %s", v.Type())
			return
		}
		if tuple, ok := v.Type().(*types.Tuple); ok {
			for j := range tuple.Len() {
				t := tuple.At(j)
				if c, ok := v.(*ssa.Call); ok && c.Call.StaticCallee() != nil {
					if ok, _ := returnsNew(c.Call.StaticCallee(), j); ok {
						continue // Extracting it reports the struct.
					}
				}
				b.addValue(t.Type(), i.Pos(), "value of type %s", t.Type())
			}
			return
		}
		if shares(v.Type()) && b.graph.choice(v) != nil {
			return // Reads of a fixed package variable need no value for its slices and maps.
		}
		b.addValue(v.Type(), i.Pos(), "value of type %s", v.Type())
	}
}

// functionValues reports functions used as values rather than called.
func (b *bodyAudit) functionValues(i ssa.Instruction, call *ssa.CallCommon) {
	var operands [8]*ssa.Value
	for _, op := range i.Operands(operands[:0]) {
		f, ok := (*op).(*ssa.Function)
		if ok && (call == nil || op != &call.Value) {
			b.add(Fix(FeatureClosure), i.Pos(), "function value %s", f.Name())
		}
	}
}

// byteArray reports a local array that has a list as its model.
func (b *bodyAudit) byteArray(a *ssa.Alloc) bool {
	return !b.writes() && b.root == (entryBoundary{}) && localBytes(a)
}

func (b *bodyAudit) alloc(v *ssa.Alloc) {
	elem := v.Type().(*types.Pointer).Elem()
	switch v.Comment {
	case "varargs", "makeslice":
		return
	case "slicelit":
		if b.writes() || b.root != (entryBoundary{}) {
			b.add(Fix(FeatureCompositeLiteral), v.Pos(), "slice literal")
		}
		b.addType(elem.Underlying().(*types.Array).Elem(), v.Pos(), "elements of %s", elem)
		return
	}
	if b.root != (entryBoundary{}) {
		return
	}
	if b.byteArray(v) {
		return
	}
	if !localAccesses(v, true) && !boxedLocal(v) && !callsOwnMethod(v) && !(returned(v) && !hasPointerReceiver(b.f.Signature)) {
		captured := false
		for _, ref := range *v.Referrers() {
			if _, ok := ref.(*ssa.MakeClosure); ok {
				captured = true
			}
		}
		if !captured {
			b.add(pointerFix(v.Type()), v.Pos(), "address of %s outlives the statement", cmp.Or(v.Comment, "a variable"))
		}
	}
	// Unsupported fields of a receiver's copy are skipped too.
	if b.recv != nil && types.Identical(elem, derefType(b.recv.Type())) || b.skips.covers(elem) {
		return
	}
	b.addType(elem, v.Pos(), "variable of type %s", elem)
}

// callsOwnMethod reports whether v is a local struct with a pointer method that
// is called on it. Other uses of its address are reported where they occur.
func callsOwnMethod(v ssa.Value) bool {
	a, ok := v.(*ssa.Alloc)
	return ok && slices.ContainsFunc(*a.Referrers(), func(ref ssa.Instruction) bool { return structCall(ref, a) != nil })
}

func (b *bodyAudit) fieldAddr(v *ssa.FieldAddr) {
	root, _ := addressPath(v)
	switch r := root.(type) {
	case *ssa.Alloc:
	case *ssa.Global:
		if d, _ := b.graph.variable(r); d != nil {
			return
		}
		b.add(Fix(FeatureGlobal), v.Pos(), "use of package variable %s", r.Name())
	case *ssa.Parameter:
		if r != b.recv && b.root.records.elem == nil {
			b.add(pointerFix(r.Type()), v.Pos(), "field access through pointer %s", r.Type())
		}
	case *ssa.IndexAddr:
	default:
		if b.root == (entryBoundary{}) && !newStruct(root) {
			b.add(pointerFix(root.Type()), v.Pos(), "field access through pointer %s", root.Type())
		}
	}
	if field := touchedField(v); field != nil && b.root == (entryBoundary{}) {
		b.addField(field, v.Pos())
	}
}

// panicOnly reports whether v is only the value of a panic.
func panicOnly(v ssa.Value) bool {
	for _, ref := range *v.Referrers() {
		if _, ok := ref.(*ssa.Panic); !ok {
			return false
		}
	}
	return len(*v.Referrers()) != 0
}

// variadicPlumbing reports a box that only fills a variadic argument list. The
// call reports the variadic callee.
func variadicPlumbing(v *ssa.MakeInterface) bool {
	for _, ref := range *v.Referrers() {
		store, ok := ref.(*ssa.Store)
		if !ok {
			return false
		}
		index, ok := store.Addr.(*ssa.IndexAddr)
		if !ok {
			return false
		}
		if a, ok := index.X.(*ssa.Alloc); !ok || a.Comment != "varargs" {
			return false
		}
	}
	return true
}

func (b *bodyAudit) binary(v *ssa.BinOp) {
	x := b.l.resolve(v.X.Type())
	if isError(x) {
		if !nilConstant(v.X) && !nilConstant(v.Y) {
			fix := Fix(FeatureError)
			if b.graph.errorVariable(v.X) != nil || b.graph.errorVariable(v.Y) != nil {
				fix = fixErrorValue
			}
			b.add(fix, v.Pos(), "comparison of two errors")
		}
		return
	}
	switch f := typeFeature(x); f {
	case FeaturePointer, FeatureMap, FeatureClosure, FeatureChan, FeatureInterface, FeatureComplex:
		if b.root == (entryBoundary{}) {
			if f == FeaturePointer && (nilConstant(v.X) || nilConstant(v.Y)) {
				b.add(pointerFix(x), v.Pos(), "%s on %s", v.Op, x)
				return
			}
			if f == FeatureInterface && (nilConstant(v.X) || nilConstant(v.Y)) {
				b.add(interfaceFix(x), v.Pos(), "%s on %s", v.Op, x)
				return
			}
			b.add(Fix(f), v.Pos(), "%s on %s", v.Op, x)
		}
	case FeatureFloat, FeatureStruct, FeatureArray:
		if b.l.floatProblem(v) != "" {
			b.add(Fix(FeatureFloatArith), v.Pos(), "%s on %s", v.Op, x)
		}
	}
}

func (b *bodyAudit) convert(v *ssa.Convert) {
	from, to := b.l.typ(v.X.Type()), b.l.typ(v.Type())
	if from == "" || to == "" {
		b.addType(v.X.Type(), v.Pos(), "conversion from %s", v.X.Type())
		return
	}
	if runeConversion(v.X.Type(), v.Type()) != "" {
		return
	}
	copies := from == "string" && to == "[]uint8" || from == "[]uint8" && to == "string"
	bits := int(8 * b.sizes.Sizeof(types.Typ[types.Int]))
	if !copies && !integerConversion(from, to, bits) && !convertsToFloat(from, to, bits) && !truncates(from, to, bits) && (from != to || !float(from)) {
		fix := FeatureConversion
		if float(from) || float(to) {
			fix = FeatureFloatArith
		}
		b.add(Fix(fix), v.Pos(), "conversion from %s to %s", v.X.Type(), v.Type())
	}
}

// recordMethod reports whether v calls a pointer method on the struct type that
// the function's pointer inputs point to.
func (b *bodyAudit) recordMethod(v *ssa.Call) bool {
	t := b.root.records.elem
	return t != nil && pointerMethod(v, types.NewPointer(t)) != nil
}

// writes reports whether the function writes its receiver or a slice, where the
// compiler does not let it build one.
func (b *bodyAudit) writes() bool {
	return b.recv != nil && hasPointerReceiver(b.f.Signature) && writesReceiver(b.f) || b.l.storesToSlice()
}

// madeHere reports whether v is a slice that the function made, also with
// append or by calling another function.
func madeHere(v ssa.Value, seen map[ssa.Value]bool) bool {
	if seen[v] {
		return true
	}
	seen[v] = true
	switch v := v.(type) {
	case *ssa.Const, *ssa.MakeSlice, *ssa.Convert, *ssa.Extract:
		return true
	case *ssa.Slice:
		_, ok := v.X.(*ssa.Alloc)
		return ok
	case *ssa.ChangeType:
		return madeHere(v.X, seen)
	case *ssa.Phi:
		return !slices.ContainsFunc(v.Edges, func(e ssa.Value) bool { return !madeHere(e, seen) })
	case *ssa.Call:
		b, ok := v.Call.Value.(*ssa.Builtin)
		return !ok || b.Name() == "append" && madeHere(v.Call.Args[0], seen)
	}
	return false
}

// ownMap reports whether m is a map that the function makes, and that it can
// fill. See builtMap.
func (b *bodyAudit) ownMap(m ssa.Value) bool {
	made, ok := m.(*ssa.MakeMap)
	return ok && !b.writes() && isMap(b.l.argument(made.Type()))
}

func (b *bodyAudit) call(v *ssa.Call) {
	c := &v.Call
	if builtin, ok := c.Value.(*ssa.Builtin); ok {
		switch name := builtin.Name(); name {
		case "len":
		case "min", "max":
		case "append", "copy", "cap", "clear", "delete":
			if (name == "clear" || name == "delete") && b.ownMap(c.Args[0]) {
				break
			}
			if b.root == (entryBoundary{}) && !(name == "append" && !b.writes() && madeHere(c.Args[0], map[ssa.Value]bool{})) {
				b.add(Fix(builtinFeatures[name]), v.Pos(), "%s on %s", name, c.Args[0].Type())
			}
		default:
			if !b.root.unwind {
				b.add(Fix(cmp.Or(builtinFeatures[name], FeatureCall)), v.Pos(), "builtin %s", name)
			}
		}
		return
	}
	b.functionValues(v, c)
	if fix, problem := b.errorQuestion(v); problem != "" {
		b.add(fix, v.Pos(), "%s", problem)
		return
	}
	if c.IsInvoke() && isError(c.Value.Type()) {
		return // See error_texts.go.
	}
	if c.IsInvoke() {
		b.add(Fix(callFeature(c)), v.Pos(), "interface method call %s", c.Method.Name())
		return
	}
	callee := c.StaticCallee()
	if callee == nil {
		if p, ok := c.Value.(*ssa.Parameter); ok {
			b.add(FixCallback, v.Pos(), "call of callback %s", p.Name())
		} else {
			b.add(Fix(FeatureClosure), v.Pos(), "call of a function value")
		}
		return
	}
	if callee.Parent() != nil {
		return // The function literal is reported where it is created.
	}
	for i, arg := range c.Args {
		if _, ok := arg.Type().Underlying().(*types.Pointer); !ok || i == 0 && (arg == b.recv || callsOwnMethod(arg) || newStruct(arg) || b.recordMethod(v)) && callee.Signature.Recv() != nil {
			continue
		}
		b.add(pointerFix(arg.Type()), v.Pos(), "pointer %s passed to %s", arg.Type(), callee.Name())
	}
	if bitCast(callee) {
		return
	}
	// The message operand is audited where it is computed.
	if standardCall(v, "errors", "New") || standardCall(v, "strconv", "Itoa") && (b.l.messageOnly(v) || constantMessage(c.Args[0])) {
		return
	}
	if b.l.hasText(v) {
		return
	}
	if errorConstructor(callee) || writesLog(callee) || b.l.formats(v) != nil {
		if problem := b.l.errorf.refused[v]; problem != "" {
			b.add(FixErrorConstructor, v.Pos(), "%s", problem)
		}
		return
	}
	fixed := new(folding).constants(c)
	if byteSearchCall(callee) != "" || foldsLoops(callee, fixed, 0) || searchesText(callee, fixed, 0) {
		return
	}
	origin, args := b.l.instance(callee)
	for _, t := range args {
		if !concreteArgument(t) && b.l.argument(t) == "" {
			b.add(Fix(FeatureGeneric), v.Pos(), "type argument %s for %s", t, origin.Name())
		}
	}
	b.calls = append(b.calls, auditCall{origin, discoveryLocation(b.dir, b.f.Prog.Fset.PositionFor(v.Pos(), false), "instruction")})
}

// errorQuestion describes a call of errors.Is, errors.As or errors.AsType.
func (b *bodyAudit) errorQuestion(c *ssa.Call) (fix Fix, problem string) {
	switch {
	case errorsFunction(c, "Is"):
		if b.graph.errorVariable(c.Call.Args[1]) == nil {
			return Fix(FeatureError), "errors.Is with a target that is not a known package variable"
		}
		return fixErrorValue, "call of errors.Is"
	case errorsFunction(c, "As"), errorsFunction(c, "AsType"):
		if t := b.l.asType(c); t == nil || types.IsInterface(t) {
			return Fix(FeatureError), "errors.As with a target that is not a local variable of a type other than an interface"
		}
		return fixErrorValue, "call of errors.As"
	}
	return "", ""
}

func nilConstant(v ssa.Value) bool {
	c, ok := v.(*ssa.Const)
	return ok && c.IsNil()
}

func constantMessage(v ssa.Value) bool {
	_, ok := v.(*ssa.Const)
	return ok
}

// receiverShape reports a struct receiver that leaves its own methods.
func (b *bodyAudit) receiverShape() {
	if b.recv == nil {
		return
	}
	ptr, ok := types.Unalias(b.recv.Type()).(*types.Pointer)
	if !ok {
		return
	}
	if _, ok := ptr.Elem().Underlying().(*types.Struct); !ok {
		return
	}
	for _, block := range b.f.Blocks {
		for _, i := range block.Instrs {
			c, ok := i.(*ssa.Call)
			if !ok || !slices.Contains(c.Call.Args, ssa.Value(b.recv)) {
				continue
			}
			if _, ok := receiverCall(c, b.recv); !ok {
				b.add(FixReceiverShape, c.Pos(), "receiver passed to something other than its own method")
			}
		}
	}
}
