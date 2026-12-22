package core

import (
	"cmp"
	"errors"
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
	FixUntouchedFields  Fix = "receiver.untouched_fields"
	FixRecordField      Fix = "type.struct_field"
	FixUnselectable     Fix = "decl.unselectable"
	FixUntagged         Fix = "untagged"
	FixScalarReceiver   Fix = "receiver.scalar"
	FixReceiverShape    Fix = "receiver.shape"
	FixGenericType      Fix = "type.generic"
	FixCallback         Fix = "func.callback"
	FixExternalCall     Fix = "call.external"
	FixErrorConstructor Fix = "call.error_constructor"
)

var fixTitles = map[Fix]string{
	FixUntouchedFields:  "Struct receivers with unsupported fields the method never touches",
	FixRecordField:      "Strings, arrays and most slices as struct fields",
	FixUnselectable:     "init functions and blank declarations, which nothing can call",
	FixUntagged:         "Other compiler limits",
	FixScalarReceiver:   "Methods on named scalars",
	FixReceiverShape:    "Pointer receiver methods with arguments, loops, calls or non-scalar results",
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
	// Confirmed is set when the compiler accepted the function with this
	// blocker lifted. That can be tested only for FixUntouchedFields.
	Confirmed bool `json:"confirmed,omitempty"`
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
}

type functionAudit struct {
	blockers []Blocker
	calls    []auditCall
}

type auditCall struct {
	callee *ssa.Function
	pos    *Location
}

// newAuditor builds every SSA body up front, so that nothing is built while
// withoutUntouchedFields has changed a type.
func newAuditor(dir string, prog *ssa.Program, ps []*packages.Package) *auditor {
	for _, p := range prog.AllPackages() {
		buildPackage(p)
	}

	a := &auditor{dir: dir, local: map[*types.Package]bool{}, own: map[*ssa.Function]*functionAudit{}, clean: map[*ssa.Function]bool{}}
	for _, p := range ps {
		a.local[p.Types] = true
		a.sizes = p.TypesSizes
	}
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
	if list, ok := a.withoutUntouchedFields(f, list); ok {
		return list
	}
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
			return x.Fix == FixRecordField || strings.HasPrefix(string(x.Fix), "receiver.")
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
			case errorConstructor(c.callee):
				add(Blocker{Fix: FixErrorConstructor, Message: "call to " + c.callee.String(), Location: c.pos, Via: via})
			case !a.externalClean(c.callee):
				add(Blocker{Fix: FixExternalCall, Message: "call to " + c.callee.String(), Location: c.pos, Via: via})
			}
		}
	}
	visit(f)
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
			if known, ok := a.clean[c.callee]; ok && !known || errorConstructor(c.callee) {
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

func errorConstructor(f *ssa.Function) bool {
	return f.Pkg != nil && f.Pkg.Pkg.Path() == "fmt" && f.Name() == "Errorf"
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
}

func (a *auditor) function(f *ssa.Function) *functionAudit {
	if done := a.own[f]; done != nil {
		return done
	}
	out := &functionAudit{}
	a.own[f] = out
	if a.accepts(f) {
		return out
	}
	a.inspect(f, out)
	return out
}

// accepts asks the compiler about a function on its own.
func (a *auditor) accepts(f *ssa.Function) bool {
	if f.Pkg == nil || f.Signature.Variadic() {
		return false
	}
	prog, err := lowerRoot(f, a.sizes)
	if err == nil {
		_, err = Render(prog, "auto")
	}
	return err == nil
}

// inspect audits the parts of f one by one.
func (a *auditor) inspect(f *ssa.Function, out *functionAudit) {
	b := bodyAudit{auditor: a, functionAudit: out, l: lowering{p: &Program{}, f: f}, f: f}
	b.defaults(f.Signature.TypeParams())
	b.defaults(f.Signature.RecvTypeParams())
	if f.Signature.TypeParams().Len() == 0 {
		b.root = b.l.entryBoundary(f.Signature)
	}
	if f.Signature.Recv() != nil && len(f.Params) > 0 {
		b.recv = f.Params[0]
	}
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
	if !pos.IsValid() {
		pos = b.f.Pos()
	}
	message := fmt.Sprintf(format, args...)
	if slices.ContainsFunc(b.blockers, func(x Blocker) bool { return x.Fix == fix && x.Message == message }) {
		return
	}
	b.blockers = append(b.blockers, Blocker{Fix: fix, Message: message, Location: discoveryLocation(b.dir, b.f.Prog.Fset.PositionFor(pos, false), "instruction")})
}

func (b *bodyAudit) addType(t types.Type, pos token.Pos, format string, args ...any) {
	for _, fix := range b.typeFixes(t) {
		b.add(fix, pos, format, args...)
	}
}

// addValue reports the type of a result or a computed value. Those can be
// errors, which the model reduces to whether they are nil. Parameters, fields
// and collection elements cannot.
func (b *bodyAudit) addValue(t types.Type, pos token.Pos, format string, args ...any) {
	if !isError(b.l.resolve(t)) {
		b.addType(t, pos, format, args...)
	}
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
			add(Fix(FeatureError))
			return
		}
		if b.l.typ(t) != "" {
			// The compiler rejects some fields only after lowering.
			if st, ok := t.Underlying().(*types.Struct); ok {
				for field := range st.Fields() {
					visit(field.Type())
					if !b.l.fieldSupported(field.Type(), false) && b.l.typ(field.Type()) != "" && !isError(field.Type()) {
						if _, ok := field.Type().Underlying().(*types.Struct); !ok {
							add(FixRecordField)
						}
					}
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
			add(Fix(FeaturePointer))
			if named, ok := types.Unalias(u.Elem()).(*types.Named); ok && named.TypeArgs().Len() > 0 {
				add(FixGenericType)
			}
		default:
			if f := typeFeature(t); f != "" {
				add(Fix(f))
			}
		}
	}
	visit(t)
	return fixes
}

func (b *bodyAudit) elements(elem types.Type, container Feature, add func(Fix), visit func(types.Type)) {
	if f := typeFeature(b.l.resolve(elem)); f != FeatureFloat && f != FeatureComplex {
		add(Fix(container))
	}
	visit(elem)
}

func (b *bodyAudit) signature() {
	sig := b.f.Signature
	if sig.Variadic() {
		b.add(Fix(FeatureVariadic), b.f.Pos(), "variadic signature")
	}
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
		b.addType(v.Type(), v.Pos(), "argument of type %s", v.Type())
	}
	for v := range sig.Results().Variables() {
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
	if named.TypeParams().Len() > 0 {
		b.add(FixGenericType, recv.Pos(), "generic receiver %s", recv.Type())
	}
	switch named.Underlying().(type) {
	case *types.Struct:
		if fields := b.unsupportedFields(named); len(fields) != 0 {
			b.add(FixUntouchedFields, recv.Pos(), "receiver %s has unsupported fields %s", recv.Type(), strings.Join(fields, ", "))
		}
	case *types.Basic:
		if fixes := b.typeFixes(named); len(fixes) != 0 {
			b.addType(named, recv.Pos(), "receiver of type %s", recv.Type())
		} else {
			b.add(FixScalarReceiver, recv.Pos(), "receiver %s is a named scalar", recv.Type())
		}
		if pointer {
			b.add(Fix(FeaturePointer), recv.Pos(), "pointer receiver %s to a non-struct", recv.Type())
		}
	default:
		b.addType(named, recv.Pos(), "receiver of type %s", recv.Type())
		if pointer {
			b.add(Fix(FeaturePointer), recv.Pos(), "pointer receiver %s to a non-struct", recv.Type())
		}
	}
}

// unsupportedFields lists the receiver fields that need support and are not
// otherwise reported, because no instruction touches them.
func (b *bodyAudit) unsupportedFields(named *types.Named) []string {
	touched := map[*types.Var]bool{}
	for _, block := range b.f.Blocks {
		for _, i := range block.Instrs {
			if field := touchedField(i); field != nil {
				touched[field] = true
			}
		}
	}
	pointer := false
	if b.recv != nil {
		_, pointer = types.Unalias(b.recv.Type()).(*types.Pointer)
	}
	var names []string
	for field := range named.Underlying().(*types.Struct).Fields() {
		if !touched[field] && !b.l.fieldSupported(field.Type(), pointer) {
			names = append(names, field.Name())
		}
	}
	return names
}

// fieldSupported reports whether a record can have a field of type t. A record
// behind a pointer receiver can hold only scalars and other records.
func (l *lowering) fieldSupported(t types.Type, pointer bool) bool {
	t = l.resolve(t)
	typ := l.typ(t)
	if typ == "" || isError(t) {
		return false
	}
	if st, ok := t.Underlying().(*types.Struct); ok && typ != zoneType {
		if _, named := t.(*types.Named); pointer && !named {
			return false
		}
		for field := range st.Fields() {
			if !l.fieldSupported(field.Type(), pointer) {
				return false
			}
		}
		return true
	}
	return supportedValueType(l.p, typ) && !(pointer && (isSlice(typ) || typ == zoneType))
}

// addField reports what an instruction needs before it can touch a field.
func (b *bodyAudit) addField(field *types.Var, pos token.Pos) {
	const format = "field %s of type %s"
	if fixes := b.typeFixes(field.Type()); len(fixes) != 0 {
		b.addType(field.Type(), pos, format, field.Name(), field.Type())
		return
	}
	pointer := false
	if b.recv != nil {
		_, pointer = types.Unalias(b.recv.Type()).(*types.Pointer)
	}
	if !b.l.fieldSupported(field.Type(), pointer) {
		b.add(FixRecordField, pos, format, field.Name(), field.Type())
	}
}

// snapshotField reports whether a pointer method can have t in its signature.
func snapshotField(t types.Type) bool {
	if isReceiverScalar(t) {
		return true
	}
	_, err := snapshotReceiver(types.NewPointer(t))
	return err == nil
}

// snapshotScalar reports whether a read-only pointer method can return t.
func snapshotScalar(t types.Type) bool {
	return isReceiverScalar(t) && primitive(types.Default(t)) != "string"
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
		if box, ok := v.X.(*ssa.MakeInterface); ok {
			if c, ok := box.X.(*ssa.Const); ok && c.Value != nil && typeFeature(c.Type()) == FeatureString {
				return
			}
		}
		if !b.root.unwind {
			b.add(Fix(FeaturePanic), v.Pos(), "panic with a value that is not a constant string")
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
		b.addType(derefType(v.X.Type()), v.Pos(), "element of %s", derefType(v.X.Type()))
		return
	case *ssa.Store:
		if g, ok := v.Addr.(*ssa.Global); ok {
			b.add(Fix(FeatureGlobal), v.Pos(), "write to package variable %s", g.Name())
		} else if _, ok := v.Addr.(ssa.Instruction); !ok && v.Addr != b.recv && b.root.records.elem == nil {
			b.add(Fix(FeaturePointer), v.Pos(), "write through %s", v.Addr.Name())
		}
		return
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
		if a, ok := v.X.(*ssa.Alloc); ok && (a.Comment == "varargs" || a.Comment == "slicelit") {
			return
		}
		if b.l.typ(v.X.Type()) != "string" && !special {
			b.add(Fix(FeatureSliceExpr), v.Pos(), "slice expression on %s", v.X.Type())
		}
	case *ssa.MakeSlice:
		if !special {
			b.add(Fix(FeatureSlice), v.Pos(), "make of %s", v.Type())
		}
	case *ssa.MakeMap:
		if !special {
			b.add(Fix(FeatureMap), v.Pos(), "map literal or make of %s", v.Type())
		}
		return
	case *ssa.MapUpdate:
		if !special {
			b.add(Fix(FeatureMap), v.Pos(), "write to %s", v.Map.Type())
		}
		return
	case *ssa.Lookup:
		if _, ok := v.X.Type().Underlying().(*types.Map); ok && !special {
			b.add(Fix(FeatureMap), v.Pos(), "read of %s", v.X.Type())
		}
	case *ssa.Range:
		if f := rangeFeature(v.X.Type()); f == FeatureRangeMap && !special {
			b.add(Fix(f), v.Pos(), "range over %s", v.X.Type())
		}
		return
	case *ssa.Next:
		return
	case *ssa.TypeAssert:
		b.add(Fix(FeatureInterface), v.Pos(), "type assertion to %s", v.AssertedType)
	case *ssa.UnOp:
		if v.Op == token.ARROW {
			b.add(Fix(FeatureChanOps), v.Pos(), "channel receive")
		}
		if g, ok := v.X.(*ssa.Global); ok && v.Op == token.MUL && b.l.zoneRead(v) == nil {
			b.add(Fix(FeatureGlobal), v.Pos(), "read of package variable %s", g.Name())
		}
		if v.Op == token.MUL && v.X == b.recv && b.recv != nil {
			return // The receiver's own fields are already reported.
		}
	case *ssa.Phi:
		loop := slices.ContainsFunc(v.Block().Preds, v.Block().Dominates)
		if loop && isError(b.l.resolve(v.Type())) {
			b.add(Fix(FeatureError), v.Pos(), "error kept across loop iterations")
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
		if tuple, ok := v.Type().(*types.Tuple); ok {
			for t := range tuple.Variables() {
				b.addValue(t.Type(), i.Pos(), "value of type %s", t.Type())
			}
			return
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

func (b *bodyAudit) alloc(v *ssa.Alloc) {
	elem := v.Type().(*types.Pointer).Elem()
	switch v.Comment {
	case "varargs":
		return
	case "slicelit":
		b.add(Fix(FeatureCompositeLiteral), v.Pos(), "slice literal")
		b.addType(elem.Underlying().(*types.Array).Elem(), v.Pos(), "elements of %s", elem)
		return
	}
	if b.root != (entryBoundary{}) {
		return
	}
	if v.Heap && !boxedLocal(v) {
		captured := false
		for _, ref := range *v.Referrers() {
			if _, ok := ref.(*ssa.MakeClosure); ok {
				captured = true
			}
		}
		if !captured {
			b.add(Fix(FeaturePointer), v.Pos(), "address of %s outlives the statement", cmp.Or(v.Comment, "a variable"))
		}
	}
	// A copy of the receiver has the receiver's fields, reported already.
	if b.recv != nil && types.Identical(elem, derefType(b.recv.Type())) {
		return
	}
	b.addType(elem, v.Pos(), "variable of type %s", elem)
}

func (b *bodyAudit) fieldAddr(v *ssa.FieldAddr) {
	root, _ := addressPath(v)
	switch r := root.(type) {
	case *ssa.Alloc:
	case *ssa.Global:
		b.add(Fix(FeatureGlobal), v.Pos(), "use of package variable %s", r.Name())
	case *ssa.Parameter:
		if r != b.recv && b.root.records.elem == nil {
			b.add(Fix(FeaturePointer), v.Pos(), "field access through pointer %s", r.Type())
		}
	case *ssa.IndexAddr:
	default:
		if b.root == (entryBoundary{}) {
			b.add(Fix(FeaturePointer), v.Pos(), "field access through pointer %s", root.Type())
		}
	}
	if field := touchedField(v); field != nil && b.root == (entryBoundary{}) {
		b.addField(field, v.Pos())
	}
}

func panicOnly(v *ssa.MakeInterface) bool {
	for _, ref := range *v.Referrers() {
		if _, ok := ref.(*ssa.Panic); !ok {
			return false
		}
	}
	return true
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
			b.add(Fix(FeatureError), v.Pos(), "comparison of two errors")
		}
		return
	}
	switch f := typeFeature(x); f {
	case FeaturePointer, FeatureMap, FeatureClosure, FeatureChan, FeatureInterface, FeatureFloat, FeatureComplex:
		if b.root == (entryBoundary{}) {
			b.add(Fix(f), v.Pos(), "%s on %s", v.Op, x)
		}
	}
}

func (b *bodyAudit) convert(v *ssa.Convert) {
	from, to := b.l.typ(v.X.Type()), b.l.typ(v.Type())
	if from == "" || to == "" {
		b.addType(v.X.Type(), v.Pos(), "conversion from %s", v.X.Type())
		return
	}
	copies := from == "string" && to == "[]uint8" || from == "[]uint8" && to == "string"
	if !copies && !integerConversion(from, to, int(8*b.sizes.Sizeof(types.Typ[types.Int]))) {
		b.add(Fix(FeatureConversion), v.Pos(), "conversion from %s to %s", v.X.Type(), v.Type())
	}
}

func (b *bodyAudit) call(v *ssa.Call) {
	c := &v.Call
	if builtin, ok := c.Value.(*ssa.Builtin); ok {
		switch name := builtin.Name(); name {
		case "len", "min", "max":
		case "append", "copy", "cap", "clear", "delete":
			if b.root == (entryBoundary{}) {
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
		if _, ok := arg.Type().Underlying().(*types.Pointer); !ok || i == 0 && arg == b.recv && callee.Signature.Recv() != nil {
			continue
		}
		b.add(Fix(FeaturePointer), v.Pos(), "pointer %s passed to %s", arg.Type(), callee.Name())
	}
	// The message operand is audited where it is computed.
	if standardCall(v, "errors", "New") || standardCall(v, "strconv", "Itoa") && (b.l.messageOnly(v) || constantMessage(c.Args[0])) {
		return
	}
	origin, args := b.l.instance(callee)
	for _, t := range args {
		if !concreteArgument(t) {
			b.add(Fix(FeatureGeneric), v.Pos(), "type argument %s for %s", t, origin.Name())
		}
	}
	b.calls = append(b.calls, auditCall{origin, discoveryLocation(b.dir, b.f.Prog.Fset.PositionFor(v.Pos(), false), "instruction")})
}

func nilConstant(v ssa.Value) bool {
	c, ok := v.(*ssa.Const)
	return ok && c.IsNil()
}

func constantMessage(v ssa.Value) bool {
	_, ok := v.(*ssa.Const)
	return ok
}

// receiverShape reports the extra limits on pointer receiver methods, which
// the read-only and writable receiver analyses enforce.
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
	sig := b.f.Signature
	writes := writesReceiver(b.f)
	if !writes {
		if sig.Params().Len() != 0 {
			b.add(FixReceiverShape, b.f.Pos(), "read-only pointer method takes arguments")
		}
		if sig.Results().Len() != 1 || !snapshotScalar(b.l.resolve(sig.Results().At(0).Type())) {
			b.add(FixReceiverShape, b.f.Pos(), "read-only pointer method does not return one scalar")
		}
	} else {
		for _, tuple := range []*types.Tuple{sig.Params(), sig.Results()} {
			for v := range tuple.Variables() {
				if !snapshotField(b.l.resolve(v.Type())) {
					b.add(FixReceiverShape, v.Pos(), "writing pointer method uses %s in its signature", v.Type())
				}
			}
		}
	}
	for _, block := range b.f.Blocks {
		for _, succ := range block.Succs {
			if succ.Dominates(block) {
				b.add(FixReceiverShape, block.Instrs[len(block.Instrs)-1].Pos(), "loop in a pointer method")
			}
		}
		for _, i := range block.Instrs {
			c, ok := i.(*ssa.Call)
			if !ok {
				continue
			}
			if writes || len(c.Call.Args) != 1 || c.Call.Args[0] != b.recv {
				b.add(FixReceiverShape, c.Pos(), "call in a pointer method other than a read-only method on the same receiver")
			}
		}
	}
}

// withoutUntouchedFields asks the compiler for the blocker behind untouched
// receiver fields. It lowers the method with a scalar in place of each such
// field and adds the next rejection to the list. No instruction touches these
// fields, so the rest of the method keeps its meaning. If the compiler accepts
// the result, the fields were the only blocker. It reports false when the
// substitution does not apply.
func (a *auditor) withoutUntouchedFields(f *ssa.Function, list []Blocker) ([]Blocker, bool) {
	fields := slices.IndexFunc(list, func(b Blocker) bool { return b.Fix == FixUntouchedFields && b.Via == "" })
	if fields < 0 || slices.ContainsFunc(list, func(b Blocker) bool { return b.Fix != FixUntouchedFields && b.Fix != FixReceiverShape }) {
		return nil, false // Something other than the receiver would stop it first.
	}
	named, ok := types.Unalias(derefType(f.Signature.Recv().Type())).(*types.Named)
	if !ok || named.TypeArgs().Len() > 0 {
		return nil, false
	}
	_, pointer := types.Unalias(f.Signature.Recv().Type()).(*types.Pointer)
	restore, ok := substituteFields(named, pointer)
	defer restore()
	if !ok {
		return nil, false
	}
	prog, err := lowerRoot(f, a.sizes)
	if err == nil {
		_, err = Render(prog, "auto")
	}
	if err == nil {
		confirmed := list[fields]
		confirmed.Confirmed = true
		return []Blocker{confirmed}, true
	}
	next := Blocker{Fix: Fix(messageFeature(err.Error())), Message: err.Error(), Source: sourceCompiler}
	var op *instructionError
	if errors.As(err, &op) {
		next.Fix = Fix(cmp.Or(op.feature, messageFeature(op.message)))
		next.Message, next.Location = op.message, discoveryLocation(a.dir, op.position, "instruction")
	}
	next.Fix = cmp.Or(next.Fix, FixUntagged)
	return withCompiler(list, next), true
}

// substituteFields replaces the unsupported fields of a struct, and of the
// structs it contains by value, with uint64 until restore runs. Field indices
// do not change. It fails on a generic struct, whose layout go/types shares.
func substituteFields(named *types.Named, pointer bool) (restore func(), ok bool) {
	original := map[*types.Named]types.Type{}
	restore = func() {
		for n, t := range original {
			n.SetUnderlying(t)
		}
	}
	l := lowering{p: &Program{}}
	ok = true
	var substitute func(*types.Struct) *types.Struct
	substitute = func(st *types.Struct) *types.Struct {
		fields := make([]*types.Var, st.NumFields())
		tags := make([]string, len(fields))
		for i := range fields {
			field := st.Field(i)
			tags[i] = st.Tag(i)
			fields[i] = field
			t := types.Unalias(field.Type())
			if l.fieldSupported(t, pointer) {
				continue
			}
			replacement := types.Type(types.Typ[types.Uint64])
			if inner, isStruct := t.Underlying().(*types.Struct); isStruct {
				n, isNamed := t.(*types.Named)
				switch {
				case !isNamed:
					if inner.NumFields() > 0 {
						replacement = substitute(inner)
					}
				case n.TypeArgs().Len() > 0:
					ok = false
				case original[n] == nil:
					original[n] = inner
					n.SetUnderlying(substitute(inner))
					continue
				default:
					continue
				}
			}
			fields[i] = types.NewField(field.Pos(), field.Pkg(), field.Name(), replacement, false)
		}
		return types.NewStruct(fields, tags)
	}
	inner := named.Underlying().(*types.Struct)
	original[named] = inner
	named.SetUnderlying(substitute(inner))
	return restore, ok
}
