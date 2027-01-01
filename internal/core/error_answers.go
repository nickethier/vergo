package core

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"reflect"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// An error is usually modeled as a flag that says whether it is nil. Code that
// asks more gets a record like that of any other interface, see variants.go. Its
// Kind also tells apart the error variables that the code compares with, such as
// io.EOF. For each question that the code asks with errors.Is or errors.As, the
// record has the answer for the errors that the error wraps. So an error is what
// its answers are, and an error from an unknown caller can have any of them.
//
// Kinds are ordered: error variables, then types that wrap nothing, then types
// that can wrap an error. Only the last ones and unknown errors, whose Kind is
// greater still, have answers that count.

// The fields Is_, As_ and In_ of a record mean nothing for an error that wraps
// nothing. Other fields follow the rules of any interface record.
const (
	ErrorValuesAssumptionKey = "error_values"
	ErrorValuesAssumption    = "An error is modeled as what it is and what it wraps, as far as the code asks with ==, errors.Is, errors.As or a type assertion. Its message is not modeled. errors.New and fmt.Errorf return new errors."
	TrustedErrorsKey         = "trusted_errors"
	TrustedErrors            = "The methods of an error that comes from outside the checked code, which the code, errors.Is, errors.As and fmt.Errorf can call, always return, change nothing and answer the same each time."
)

const errorRecord = "record:error"

// errorQuestions is what a call graph asks about errors.
type errorQuestions struct {
	vars       []*ssa.Global // compared with or looked for
	is         []*ssa.Global // looked for with errors.Is
	as         []types.Type  // looked for with errors.As
	leaves     int           // how many of the types, which come first, wrap nothing
	identities bool          // compare outside errors by identity
	texts      bool          // The model has the message of an error, see error_texts.go.
	root       *ssa.Function // the function under proof, or nil if it calls itself
	made       []*ssa.Call   // calls that make an error which root compares, see error_equality.go
}

// ErrorAnswer describes what an error record says about one question.
type ErrorAnswer struct {
	Of    string // an error variable or a type
	Kinds []int  // of the errors that it is, or that wrap it by their declaration
	Field int    // whether the error wraps it
	Value int    `json:",omitempty"` // the value that it wraps, for a type
}

// errorOrigin is an error that a declaration or a package variable holds.
type errorOrigin struct {
	variable *ssa.Global   // nil for a part of another variable
	made     ssa.Value     // a call that makes it, or the conversion of a value
	through  []*ssa.Global // variables that copy it, for the variable that holds it
}

// errorsFunction recognizes a function of package errors.
func errorsFunction(c *ssa.Call, name string) bool {
	f := c.Call.StaticCallee()
	if f != nil && f.Origin() != nil {
		f = f.Origin()
	}
	return f != nil && f.Pkg != nil && f.Pkg.Pkg.Path() == "errors" && f.Pkg.Func(name) == f
}

// asTarget returns the variable whose address errors.As gets, if nothing else
// can reach it.
func asTarget(c *ssa.Call) *ssa.Alloc {
	if !errorsFunction(c, "As") {
		return nil
	}
	box, ok := c.Call.Args[1].(*ssa.MakeInterface)
	if !ok {
		return nil
	}
	a, ok := box.X.(*ssa.Alloc)
	if !ok || !targetOnly(a) {
		return nil
	}
	return a
}

// targetOnly reports whether a is only read, set and given to errors.As, which
// does not keep it.
func targetOnly(a *ssa.Alloc) bool {
	found := false
	for _, ref := range *a.Referrers() {
		switch v := ref.(type) {
		case *ssa.MakeInterface:
			for _, use := range *v.Referrers() {
				c, ok := use.(*ssa.Call)
				if !ok || !errorsFunction(c, "As") || c.Call.Args[1] != v {
					return false
				}
				found = true
			}
		case *ssa.Store:
			if v.Addr != a {
				return false
			}
		case *ssa.UnOp:
			if v.Op != token.MUL {
				return false
			}
		case *ssa.FieldAddr:
			if !localAccesses(v, true) {
				return false
			}
		default:
			return false
		}
	}
	return found
}

// asType returns the type that a call of errors.As or errors.AsType looks for.
func (l *lowering) asType(c *ssa.Call) types.Type {
	if a := asTarget(c); a != nil {
		return l.resolve(derefType(a.Type()))
	}
	if errorsFunction(c, "AsType") {
		return l.resolve(c.Call.StaticCallee().Signature.Results().At(0).Type())
	}
	return nil
}

// errorVariable returns the package variable that v always reads, looking
// through variables that copy another one.
func (g *graph) errorVariable(v ssa.Value) *ssa.Global {
	if c := g.choice(v); c != nil && c.key == nil && c.other.origin != nil {
		return c.other.origin.variable
	}
	return nil
}

// errorData reads the declaration of an error variable.
func (g *graph) errorData(v ssa.Value, depth int) *data {
	unknown := opaqueData(v.Type())
	if depth > 8 {
		return unknown
	}
	switch x := v.(type) {
	case *ssa.UnOp:
		if from, ok := x.X.(*ssa.Global); ok && x.Op == token.MUL {
			if d, _ := g.variable(from); d != nil && d.err && d.origin != nil && !g.readsEarly(x, from) {
				origin := *d.origin
				origin.through = append(slices.Clip(origin.through), from)
				copied := *d
				copied.origin = &origin
				return &copied
			}
		}
	case *ssa.Call:
		if makesError(x) {
			return &data{typ: x.Type(), err: true, origin: &errorOrigin{made: x}}
		}
		// As in fs.ErrNotExist, which a function takes from an internal package.
		f := x.Call.StaticCallee()
		if f == nil || f.Pkg == nil || len(x.Call.Args) != 0 {
			break
		}
		buildPackage(f.Pkg)
		if len(f.Blocks) != 1 {
			break
		}
		if ret, ok := f.Blocks[0].Instrs[len(f.Blocks[0].Instrs)-1].(*ssa.Return); ok && len(ret.Results) == 1 {
			for _, inst := range f.Blocks[0].Instrs {
				if _, store := inst.(*ssa.Store); store {
					return unknown
				}
			}
			return g.errorData(ret.Results[0], depth+1)
		}
	case *ssa.MakeInterface:
		// Formatting such an error must be harmless too. NaN is not equal to itself.
		if t := x.X.Type(); types.Comparable(t) && !holdsFloat(t) && !types.IsInterface(t) && !g.wraps(t) && g.fresh().boxedProblem(t) == "" {
			return &data{typ: x.Type(), err: true, origin: &errorOrigin{made: x}}
		}
	}
	return unknown
}

// wraps reports whether errors.Is or errors.As calls a method of t.
func (g *graph) wraps(t types.Type) bool {
	methods := g.program.MethodSets.MethodSet(t)
	return slices.ContainsFunc([]string{"Is", "As", "Unwrap"}, func(name string) bool { return methods.Lookup(nil, name) != nil })
}

// declaredChain follows what an error in a declaration wraps. It returns the
// errors in the chain, without the error itself.
func (g *graph) declaredChain(made ssa.Value, depth int) (chain []*errorOrigin, ok bool) {
	c, call := made.(*ssa.Call)
	if !call || standardCall(c, "errors", "New") {
		return nil, true // errorData accepts only values that wrap nothing.
	}
	args, ok := wrappedArguments(c)
	if !ok || depth > 8 {
		return nil, false
	}
	for _, a := range args {
		if x, ok := a.(*ssa.ChangeInterface); ok {
			a = x.X
		}
		if x, ok := a.(*ssa.MakeInterface); ok && !isError(x.Type()) {
			if g.wraps(x.X.Type()) {
				return nil, false
			}
			chain = append(chain, &errorOrigin{made: x})
			continue
		}
		d := g.errorData(a, depth+1)
		if d.origin == nil {
			return nil, false
		}
		more, ok := g.declaredChain(d.origin.made, depth+1)
		if !ok {
			return nil, false
		}
		chain = append(append(chain, d.origin), more...)
	}
	return chain, true
}

// held is the type of the value that o turns into an error, or nil if a call
// makes o.
func (o *errorOrigin) held() types.Type {
	if box, ok := o.made.(*ssa.MakeInterface); ok {
		return box.X.Type()
	}
	return nil
}

// canEqual reports whether two errors from different declarations can be equal
// in Go, which compares the values that they hold. Two calls of errors.New never
// return the same pointer, and neither do two of &T{}, unless T has no size.
func (g *graph) canEqual(a, b *errorOrigin) bool {
	s, t := a.held(), b.held()
	if s == nil || t == nil || !types.Identical(s, t) {
		return false
	}
	x, y := a.made.(*ssa.MakeInterface).X, b.made.(*ssa.MakeInterface).X
	if p, ok := t.Underlying().(*types.Pointer); ok {
		_, newX := x.(*ssa.Alloc)
		_, newY := y.(*ssa.Alloc)
		return !(newX && newY && !sizeless(p.Elem()) || newX && nilConstant(y) || newY && nilConstant(x))
	}
	return !g.errors.order.declared(x).differs(g.errors.order.declared(y))
}

// sizeless reports whether values of type t take no memory. Go does not say
// whether pointers to two of them are equal.
func sizeless(t types.Type) bool {
	switch u := t.Underlying().(type) {
	case *types.Struct:
		for f := range u.Fields() {
			if !sizeless(f.Type()) {
				return false
			}
		}
		return true
	case *types.Array:
		return u.Len() == 0 || sizeless(u.Elem())
	}
	return false
}

// differs reports whether two values of the same type are known to be unequal.
func (d *data) differs(e *data) bool {
	if d.opaque || e.opaque {
		return false
	}
	switch u := d.typ.Underlying().(type) {
	case *types.Basic:
		if holdsFloat(u) {
			return false // Two constants can round to the same number.
		}
		if d.value == nil && e.value == nil {
			return false
		}
		zero := func(v constant.Value) bool {
			return v == nil || v.Kind() == constant.Int && constant.Sign(v) == 0 || v.Kind() == constant.Bool && !constant.BoolVal(v) || v.Kind() == constant.String && constant.StringVal(v) == ""
		}
		if d.value == nil || e.value == nil {
			return zero(d.value) != zero(e.value)
		}
		return !constant.Compare(d.value, token.EQL, e.value)
	case *types.Struct:
		for i := range u.NumFields() {
			if u.Field(i).Name() != "_" && d.part(i).differs(e.part(i)) {
				return true
			}
		}
	case *types.Array:
		for _, parts := range []map[int]*data{d.parts, e.parts} {
			for i := range parts {
				if d.part(i).differs(e.part(i)) {
					return true
				}
			}
		}
	}
	return false
}

// alike explains why the model, which knows an error by its variable, cannot
// tell what o is. Another variable that the code asks about can hold an equal
// value, or one that is equal to what o wraps.
func (g *graph) alike(o *errorOrigin) string {
	q := g.variants.errors
	find := func(o *errorOrigin, among []*ssa.Global) *ssa.Global {
		for _, x := range among {
			if d, _ := g.variable(x); x != o.variable && d != nil && d.origin != nil && g.canEqual(o, d.origin) {
				return x
			}
		}
		return nil
	}
	name := "an error in a package variable"
	if o.variable != nil {
		name = "error variable " + o.variable.Name()
	}
	if x := find(o, q.vars); x != nil {
		return fmt.Sprintf("%s can be equal to %s, because both hold a %s, and the model would tell them apart", name, x.Name(), types.TypeString(o.held(), (*types.Package).Name))
	}
	chain, _ := g.declaredChain(o.made, 0)
	for _, inner := range chain {
		if x := find(inner, q.is); x != nil {
			return fmt.Sprintf("%s wraps an error that can be equal to %s, and the model would tell them apart", name, x.Name())
		}
	}
	return ""
}

// wrappedArguments returns the arguments of a call of fmt.Errorf that the error
// wraps, as the values stored in its argument list. It fails for a format that it
// cannot read, unless no argument can be an error.
func wrappedArguments(c *ssa.Call) (args []ssa.Value, ok bool) {
	if nilConstant(c.Call.Args[1]) {
		return nil, true
	}
	if parts, _ := errorfParts(c); parts == nil {
		// No other verb makes the error wrap something.
		verbs, ok := formatVerbs(c)
		return nil, ok && !slices.Contains(verbs, 'w')
	}
	array := c.Call.Args[1].(*ssa.Slice).X.(*ssa.Alloc)
	stored := make([]ssa.Value, derefType(array.Type()).Underlying().(*types.Array).Len())
	some := false
	for _, ref := range *array.Referrers() {
		cell, ok := ref.(*ssa.IndexAddr)
		if !ok {
			continue
		}
		at, ok := constantIndex(cell.Index)
		if !ok || at >= int64(len(stored)) {
			return nil, false
		}
		v := (*cell.Referrers())[0].(*ssa.Store).Val
		stored[at] = v
		some = some || canBeError(v)
	}
	if !some {
		return nil, true
	}
	format, isConst := c.Call.Args[0].(*ssa.Const)
	if !isConst || format.Value == nil || format.Value.Kind() != constant.String {
		return nil, false
	}
	at := 0
	for rest := constant.StringVal(format.Value); ; {
		_, after, found := strings.Cut(rest, "%")
		if !found {
			return args, true
		}
		after = strings.TrimLeft(after, "+-# 0123456789.")
		if after == "" || strings.ContainsRune("*[", rune(after[0])) {
			return nil, false
		}
		verb := after[0]
		rest = after[1:]
		if verb == '%' {
			continue
		}
		if at >= len(stored) {
			return nil, false
		}
		if verb == 'w' && unknownBox(stored[at]) {
			return nil, false
		}
		if verb == 'w' && canBeError(stored[at]) && !slices.Contains(args, stored[at]) {
			args = append(args, stored[at])
		}
		at++
	}
}

// canBeError reports whether v, an argument of fmt.Errorf, can hold an error.
func canBeError(v ssa.Value) bool {
	switch x := v.(type) {
	case *ssa.MakeInterface:
		return types.NewMethodSet(x.X.Type()).Lookup(nil, "Error") != nil
	case *ssa.ChangeInterface:
		return true
	}
	return unknownBox(v)
}

// holdsError reports whether a value of type t is an error or contains one.
func holdsError(t types.Type, seen map[types.Type]bool) bool {
	t = types.Unalias(t)
	if isError(t) {
		return true
	}
	if seen[t] {
		return false
	}
	seen[t] = true
	switch u := t.Underlying().(type) {
	case *types.Pointer:
		return holdsError(u.Elem(), seen)
	case *types.Slice:
		return holdsError(u.Elem(), seen)
	case *types.Array:
		return holdsError(u.Elem(), seen)
	case *types.Struct:
		for f := range u.Fields() {
			if holdsError(f.Type(), seen) {
				return true
			}
		}
	}
	return false
}

// mayAsk reports whether ask has to look at inst.
func mayAsk(inst ssa.Instruction) bool {
	switch v := inst.(type) {
	case *ssa.BinOp:
		return isError(v.X.Type())
	case *ssa.TypeAssert:
		return isError(v.X.Type())
	case *ssa.FieldAddr:
		return isError(derefType(v.Type()))
	case *ssa.Field:
		return isError(v.Type())
	case *ssa.IndexAddr:
		return isError(derefType(v.Type()))
	case *ssa.Call:
		return v.Call.IsInvoke() && isError(v.Call.Value.Type()) || errorsFunction(v, "Is") || errorsFunction(v, "As") || errorsFunction(v, "AsType")
	}
	return false
}

// ask adds what inst asks about errors. hold adds a type to those that an
// error can have. It reports whether the flag cannot describe the answer.
func (q *errorQuestions) ask(g *graph, inst ssa.Instruction, hold func(types.Type)) bool {
	variable := func(v ssa.Value) *ssa.Global {
		x := g.errorVariable(v)
		if x != nil && !slices.Contains(q.vars, x) {
			q.vars = append(q.vars, x)
		}
		return x
	}
	switch v := inst.(type) {
	case *ssa.BinOp:
		if !isError(v.X.Type()) || !isError(v.Y.Type()) || nilConstant(v.X) || nilConstant(v.Y) {
			return false
		}
		if variable(v.Y) == nil && variable(v.X) == nil {
			q.askEqual(g, v.X, hold)
			q.askEqual(g, v.Y, hold)
		}
		return true
	case *ssa.TypeAssert:
		return isError(v.X.Type())
	case *ssa.FieldAddr:
		return isError(derefType(v.Type()))
	case *ssa.Field:
		return isError(v.Type())
	case *ssa.IndexAddr:
		return isError(derefType(v.Type())) && !variadicError(v)
	case *ssa.Call:
		if v.Call.IsInvoke() {
			return isError(v.Call.Value.Type())
		}
		if errorsFunction(v, "Is") {
			if x := variable(v.Call.Args[1]); x != nil && !slices.Contains(q.is, x) {
				q.is = append(q.is, x)
			}
			return true
		}
		var t types.Type
		if a := asTarget(v); a != nil {
			t = derefType(a.Type())
		} else if errorsFunction(v, "AsType") {
			t = v.Call.StaticCallee().Signature.Results().At(0).Type()
		}
		if t != nil && !types.IsInterface(t) {
			t = types.Unalias(t)
			hold(t)
			if !slices.ContainsFunc(q.as, func(x types.Type) bool { return types.Identical(x, t) }) {
				q.as = append(q.as, t)
			}
		}
		return t != nil || errorsFunction(v, "As")
	}
	return false
}

// variadicError reports whether addr is a place in an argument list.
func variadicError(addr *ssa.IndexAddr) bool {
	a, ok := addr.X.(*ssa.Alloc)
	return ok && a.Comment == "varargs"
}

// errorsOnly leaves out the interfaces besides errors.
func (s *variantSet) errorsOnly() *variantSet {
	out := *s
	out.types = map[string][]types.Type{errorRecord: s.types[errorRecord]}
	return &out
}

// answers reports whether errors in this graph are records.
func (g *graph) answers() bool { return g.variants != nil && g.variants.errors != nil }

func (l *lowering) errorFail(inst ssa.Instruction, problem string) *instructionError {
	err := l.fail(inst, problem)
	err.message, err.feature = problem, FeatureError
	return err
}

// keepsError reports whether the model of an error needs the value of type t that
// it holds.
func (g *graph) keepsError(t types.Type) bool {
	if !g.answers() {
		return false
	}
	return g.wraps(t) || g.variants.index(types.Universe.Lookup("error").Type(), t) != 0 || slices.ContainsFunc(g.variants.errors.vars, func(v *ssa.Global) bool {
		d, _ := g.variable(v)
		box, ok := d.origin.made.(*ssa.MakeInterface)
		return ok && types.Identical(box.X.Type(), t)
	})
}

// checkMethods records if formatting an error that holds a value of type t could
// do more than build a string.
func (l *lowering) checkMethods(inst *ssa.MakeInterface, t types.Type) {
	if numError(inst) {
		l.p.Erased |= erasedNumError
	} else if problem := l.boxedProblem(t); problem != "" && l.graph.loudError == nil {
		l.graph.loudError = l.errorFail(inst, problem)
	}
}

// keepsCode reports whether codeError gives the error its type and value, so that
// the unit can keep it as an integer although something needs them.
func (g *graph) keepsCode(t types.Type) bool {
	return g.errorTexts() && !g.wraps(t) && !slices.ContainsFunc(g.variants.errors.vars, func(v *ssa.Global) bool {
		d, _ := g.variable(v)
		return d.origin.held() != nil && types.Identical(d.origin.held(), t)
	})
}

// codeError is the model of an error of type t that the unit keeps as an integer.
// Nothing asks about its type or value, because keepsError holds for the others,
// or the error gets both.
func (l *lowering) codeError(code *Expr, t types.Type) *Expr {
	if code == nil || !l.answers() {
		return codeFlag(code)
	}
	if of := types.Universe.Lookup("error").Type(); l.errorTexts() {
		kind := l.variants.index(of, t)
		e := l.variant(of, t, code)
		if kind == 0 || e == nil || l.p.Records[e.Type].Types[kind-1].Field == 0 {
			return nil
		}
		zero := &Expr{Op: "const", Type: code.Type, Value: "0"}
		if e.Args[variantKind] = (&Expr{Op: "lookup", Type: "uint8", Args: []*Expr{code, zero, kindLiteral(0), kindLiteral(kind)}}); code.Op == "const" {
			if e.Args[variantKind] = kindLiteral(kind); code.Value == "0" {
				return l.zeroRecord(e.Type)
			}
		}
		return e
	}
	e := l.newError(nil)
	if e == nil {
		return nil
	}
	if code.Op != "const" {
		e.Args[variantKind] = &Expr{Op: "lookup", Type: "uint8", Args: []*Expr{code, {Op: "const", Type: code.Type, Value: "0"}, kindLiteral(0), kindLiteral(otherKind)}}
	} else if code.Value == "0" {
		return l.zeroRecord(e.Type)
	}
	return e
}

// kindsBefore is the number of Kinds before those of the types.
func (s *variantSet) kindsBefore(key string) int {
	if key == errorRecord && s.errors != nil {
		return len(s.errors.vars)
	}
	return 0
}

func globalName(v *ssa.Global) string { return v.Pkg.Pkg.Path() + "." + v.Name() }

// answerFields adds the answers to r, the record of errors.
func (l *lowering) answerFields(r *Record, used map[string]bool) {
	q := l.variants.errors
	name := func(prefix, of string) string {
		base := prefix + of
		out := base
		for n := 2; used[out]; n++ {
			out = fmt.Sprintf("%s_%d", base, n)
		}
		used[out] = true
		return out
	}
	r.Leaves = len(q.vars) + q.leaves
	for _, x := range q.is {
		a := ErrorAnswer{Of: "var " + globalName(x), Field: len(r.Fields)}
		for i, y := range q.vars {
			if y == x {
				a.Kinds = append(a.Kinds, i+1)
				continue
			}
			d, _ := l.variable(y)
			if chain, _ := l.declaredChain(d.origin.made, 0); wrapsVariable(chain, x) {
				a.Kinds = append(a.Kinds, i+1)
			}
		}
		r.Fields = append(r.Fields, Field{name("Is_", x.Name()), "bool"})
		r.Answers = append(r.Answers, a)
	}
	for _, t := range q.as {
		kind := l.variants.index(types.Universe.Lookup("error").Type(), t)
		if kind == 0 {
			continue
		}
		a := ErrorAnswer{Of: types.TypeString(t, (*types.Package).Path), Kinds: []int{kind}, Field: len(r.Fields)}
		r.Fields = append(r.Fields, Field{name("As_", variantName(t)), "bool"})
		if f := r.Types[kind-1].Field; f != 0 {
			a.Value = len(r.Fields)
			r.Fields = append(r.Fields, Field{name("In_", variantName(t)), r.Fields[f].Type})
		}
		r.Answers = append(r.Answers, a)
	}
	if q.identities {
		r.Identity = len(r.Fields)
		r.Fields = append(r.Fields, Field{name("Identity", ""), "uint64"})
	}
	if q.texts {
		r.Message = len(r.Fields)
		r.Fields = append(r.Fields, Field{name("Message", ""), "string"})
	}
}

// checkQuestions explains why a question has no model.
func (g *graph) checkQuestions() string {
	q := g.variants.errors
	for _, x := range q.vars {
		d, problem := g.variable(x)
		if d == nil {
			return fmt.Sprintf("error variable %s: %s", x.Name(), problem)
		}
		chain, ok := g.declaredChain(d.origin.made, 0)
		if !ok {
			return fmt.Sprintf("error variable %s wraps an error that Vergo cannot find", x.Name())
		}
		if problem := g.alike(d.origin); problem != "" {
			return problem
		}
		for _, o := range append(chain, d.origin) {
			t := o.held()
			if t != nil && slices.ContainsFunc(g.variants.types[errorRecord], func(x types.Type) bool { return types.Identical(x, t) }) {
				return fmt.Sprintf("error variable %s holds or wraps a %s, which the code also looks for", x.Name(), types.TypeString(t, (*types.Package).Name))
			}
		}
	}
	return ""
}

// newError is the model of a non-nil error that is none of the listed ones. It is
// nil if the model needs the message of the error and message is nil.
func (l *lowering) newError(message *Expr) *Expr {
	// Built-in models can make an error without an SSA conversion. Two such
	// errors must never compare equal just because both identities default to 0.
	if l.answers() && l.variants.errors.identities {
		return nil
	}
	return l.errorValue(message)
}

func (l *lowering) errorValue(message *Expr) *Expr {
	if !l.answers() {
		return &Expr{Op: "const", Type: errorFlag, Value: "true"}
	}
	typ := l.typ(types.Universe.Lookup("error").Type())
	if typ == "" || l.errorTexts() && message == nil {
		return nil
	}
	e := l.zeroRecord(typ)
	e.Args[variantKind] = kindLiteral(otherKind)
	if l.errorTexts() {
		e.Args[l.p.Records[typ].Message] = message
	}
	return e
}

// declaredError is the model of an error from a declaration.
func (l *lowering) declaredError(d *data) *Expr {
	if !d.err {
		return l.zeroRecord(l.typ(d.typ))
	}
	if d.origin == nil {
		return nil
	}
	message := l.declaredText(d.origin)
	q := l.variants.errors
	i := slices.Index(q.vars, d.origin.variable)
	if i >= 0 && message == nil {
		message = &Expr{Op: "const", Type: "string"} // Its Kind says what the message is.
	}
	if q.identities && (i < 0 || d.origin.variable == nil) {
		return nil
	}
	e := l.errorValue(message)
	if e == nil {
		return nil
	}
	if i >= 0 && d.origin.variable != nil {
		e.Args[variantKind] = kindLiteral(i + 1)
		return e
	}
	chain, ok := l.declaredChain(d.origin.made, 0)
	for _, o := range append(slices.Clip(chain), d.origin) {
		t := o.held()
		ok = ok && (t == nil || l.variants.index(types.Universe.Lookup("error").Type(), t) == 0)
	}
	if !ok || l.alike(d.origin) != "" {
		return nil // The model would need the contents of a value.
	}
	for i, x := range q.is {
		if wrapsVariable(chain, x) {
			e.Args[l.p.Records[e.Type].Answers[i].Field] = boolLiteral(true)
		}
	}
	return e
}

func wrapsVariable(chain []*errorOrigin, x *ssa.Global) bool {
	return slices.ContainsFunc(chain, func(o *errorOrigin) bool { return o.variable == x })
}

// boxedError is the model of value x of type held as an error.
func (l *lowering) boxedError(env bindings, inst *ssa.MakeInterface, held types.Type, x *Expr) (*Expr, error) {
	for _, v := range l.variants.errors.vars {
		d, _ := l.variable(v)
		if box, ok := d.origin.made.(*ssa.MakeInterface); ok && types.Identical(box.X.Type(), held) {
			return nil, l.fail(inst, fmt.Sprintf("error that can be equal to the variable %s", v.Name()))
		}
	}
	l.checkMethods(inst, held)
	if l.typ(inst.Type()) == "" {
		return nil, l.fail(inst, "error without a model")
	}
	var e *Expr
	if l.variants.index(inst.Type(), held) == 0 {
		if e = l.newError(nil); e == nil {
			return nil, l.errorFail(inst, noMessage).because(errMessage)
		}
	} else if e = l.variant(inst.Type(), held, x); e == nil {
		return nil, l.fail(inst, "error made from a value that has no model")
	}
	if !l.wraps(held) || len(l.p.Records[e.Type].Answers) == 0 {
		return e, nil
	}
	inner := l.unwrapped(env, inst, held, x)
	if newStruct(inst.X) && x != nil && !nonNil(l.facts, l.field(x, pointerFlag)) {
		inner = l.zeroRecord(e.Type) // No run gets here.
	}
	if inner == nil {
		return nil, l.fail(inst, "error whose Is, As or Unwrap method Vergo cannot follow")
	}
	return e, l.wrapInto(e, []*Expr{inner}, inst)
}

// unwrapped returns the field that the Unwrap method of a type returns, if that
// is all it does and x cannot be a nil pointer.
func (l *lowering) unwrapped(env bindings, inst *ssa.MakeInterface, held types.Type, x *Expr) *Expr {
	methods := types.NewMethodSet(held)
	sel := methods.Lookup(nil, "Unwrap")
	if x == nil || sel == nil || methods.Lookup(nil, "Is") != nil || methods.Lookup(nil, "As") != nil || len(sel.Index()) != 1 {
		return nil
	}
	f := l.program.FuncValue(sel.Obj().(*types.Func))
	if f == nil || f.Pkg == nil {
		return nil
	}
	buildPackage(f.Pkg)
	if len(f.Blocks) != 1 || len(f.Params) != 1 || f.Signature.Results().Len() != 1 || !isError(f.Signature.Results().At(0).Type()) {
		return nil
	}
	ret, ok := f.Blocks[0].Instrs[len(f.Blocks[0].Instrs)-1].(*ssa.Return)
	if !ok {
		return nil
	}
	v := ret.Results[0]
	if load, ok := v.(*ssa.UnOp); ok && load.Op == token.MUL {
		v = load.X
	}
	receiver := func(v ssa.Value) bool {
		a, ok := v.(*ssa.Alloc)
		return v == f.Params[0] || ok && slices.ContainsFunc(*a.Referrers(), func(ref ssa.Instruction) bool {
			s, ok := ref.(*ssa.Store)
			return ok && s.Addr == a && s.Val == f.Params[0]
		})
	}
	index := -1
	switch a := v.(type) {
	case *ssa.FieldAddr:
		if receiver(a.X) {
			index = a.Field
		}
	case *ssa.Field:
		if a.X == f.Params[0] {
			index = a.Field
		}
	}
	if index < 0 {
		return nil
	}
	if structPointer(held) != nil {
		if !nonNil(l.facts, l.field(x, pointerFlag)) {
			return nil
		}
		x = l.field(x, pointerValue)
	}
	if e := l.goField(x, index); e != nil {
		return e
	}
	// A struct that an error can hold has no field for the error inside it.
	if set, known := literalField(inst, index); known && set == nil {
		return l.zeroRecord(l.typ(inst.Type()))
	} else if known {
		return l.value(env, set)
	}
	return nil
}

// literalField returns what field i of a struct literal is set to, or nil for a
// field that is left out. The literal, or its address, becomes an error in inst.
// It fails if the field could have another value there.
func literalField(inst *ssa.MakeInterface, i int) (set ssa.Value, known bool) {
	read := ssa.Instruction(inst)
	v := inst.X
	if load, ok := v.(*ssa.UnOp); ok && load.Op == token.MUL {
		read, v = load, load.X
	}
	a, ok := v.(*ssa.Alloc)
	if !ok || a.Block() != read.Block() {
		return nil, false
	}
	for _, ref := range *a.Referrers() {
		switch ref := ref.(type) {
		case *ssa.MakeInterface:
		case *ssa.UnOp:
			if ref.Op != token.MUL {
				return nil, false
			}
		case *ssa.FieldAddr:
			if !localAccesses(ref, true) {
				return nil, false
			}
			if ref.Field != i {
				continue
			}
			for _, use := range *ref.Referrers() {
				store, ok := use.(*ssa.Store)
				if !ok {
					continue
				}
				list := a.Block().Instrs
				if set != nil || store.Block() != a.Block() || slices.Index(list, ssa.Instruction(store)) > slices.Index(list, read) {
					return nil, false
				}
				set = store.Val
			}
		default:
			return nil, false
		}
	}
	return set, true
}

// wrapInto sets the answers of e, a new error that wraps the errors in inner.
func (l *lowering) wrapInto(e *Expr, inner []*Expr, inst ssa.Instruction) error {
	r := l.p.Records[e.Type]
	for i, a := range r.Answers {
		found, value, err := l.answer(i, inner, nil, inst)
		if err != nil {
			return err
		}
		e.Args[a.Field] = found
		if a.Value != 0 {
			e.Args[a.Value] = value
		}
	}
	return nil
}

// answer looks for the subject of answer i in errors, one after the other. For a
// type, it also returns the first value, or other if there is none.
func (l *lowering) answer(i int, errors []*Expr, other *Expr, inst ssa.Instruction) (found, value *Expr, err error) {
	r := l.p.Records[errorRecord]
	a := r.Answers[i]
	if a.Value != 0 && other == nil {
		other = l.zeroField(r.Fields[a.Value].Type, map[string]*Expr{})
	}
	// Leave out what is known not to have it.
	var left []*Expr
	for _, e := range errors {
		kind := l.field(e, variantKind)
		if kind.Op != "const" {
			left = append(left, e)
			continue
		}
		n := constantKind(kind)
		if slices.Contains(a.Kinds, n) {
			if len(left) != 0 {
				left = append(left, e)
				continue
			}
			if a.Value != 0 {
				value = l.field(e, r.Types[n-1].Field)
			}
			return boolLiteral(true), value, nil
		}
		if n <= r.Leaves {
			continue
		}
		if inside := l.field(e, a.Field); inside.Op == "const" && inside.Value == "false" {
			continue
		} else if len(left) == 0 && inside.Op == "const" {
			if a.Value != 0 {
				value = l.field(e, a.Value)
			}
			return inside, value, nil
		}
		left = append(left, e)
	}
	if len(left) == 0 {
		return boolLiteral(false), other, nil
	}
	if len(left) > maxWrapped {
		return nil, nil, l.fail(inst, "error that wraps too many others")
	}
	id := l.answerCallee(i, len(left))
	args := left
	if a.Value != 0 {
		args = append(slices.Clone(left), other)
	}
	call := &Expr{Op: "call", Type: "bool", ID: id, Args: args}
	l.renderSite(call, inst.Pos())
	l.p.locations.checks[call] = l.site(inst)
	l.asked = append(l.asked, call)
	if a.Value == 0 {
		return call, nil, nil
	}
	call.Type = "tuple"
	return callResult(call, "bool", 1), callResult(call, r.Fields[a.Value].Type, 0), nil
}

// maxWrapped bounds how many errors one search looks at.
const maxWrapped = 4

func constantKind(e *Expr) int {
	n := 0
	fmt.Sscan(e.Value, &n)
	return n
}

// answerCallee returns the function that looks for the subject of answer i in n
// errors.
func (l *lowering) answerCallee(i, n int) int {
	key := fmt.Sprintf("errors %d %d", i, n)
	if id, ok := l.fixedCallees[key]; ok {
		return id
	}
	id := len(l.p.Callees)
	l.p.Callees = append(l.p.Callees, answerProgram(l.p, i, n))
	if l.fixedCallees == nil {
		l.fixedCallees = map[string]int{}
	}
	l.fixedCallees[key] = id
	return id
}

// answerProgram stands for errors.Is and errors.As. Its inputs are n errors and,
// for a type, the value to return if none of them has it.
func answerProgram(p *Program, i, n int) *Program {
	r := p.Records[errorRecord]
	a := r.Answers[i]
	q := &Program{Version: wireVersion(valueIR), Bits: p.Bits, Package: "errors", Function: "Is", TypeArgs: []string{a.Of}, Records: p.Records, Inputs: slices.Repeat([]string{errorRecord}, n), Results: []string{"bool"}}
	value := func(e *Expr) []*Expr { return nil }
	if a.Value != 0 {
		typ := r.Fields[a.Value].Type
		q.Function, q.Inputs, q.Results = "As", append(q.Inputs, typ), []string{typ, "bool"}
		value = func(e *Expr) []*Expr { return []*Expr{e} }
	}
	field := func(e *Expr, i int) *Expr {
		return &Expr{Op: "field", Type: r.Fields[i].Type, ID: i, Args: []*Expr{e}}
	}
	result := func(found *Expr, v *Expr) *Node {
		return &Node{Kind: "return", Values: append(value(v), found)}
	}
	var search func(k int) *Node
	search = func(k int) *Node {
		e := &Expr{Op: "arg", Type: errorRecord, ID: k}
		if k == n {
			if a.Value != 0 {
				e.Type = r.Fields[a.Value].Type
			}
			return result(boolLiteral(false), e)
		}
		inside := result(field(e, a.Field), nil)
		if k != n-1 || a.Value != 0 {
			var v *Expr
			if a.Value != 0 {
				v = field(e, a.Value)
			}
			inside = &Node{Kind: "branch", Cond: field(e, a.Field), Yes: result(boolLiteral(true), v), No: search(k + 1)}
		}
		kind := field(e, variantKind)
		out := &Node{Kind: "branch", Cond: &Expr{Op: "<", Type: "bool", Args: []*Expr{kindLiteral(r.Leaves), kind}}, Yes: inside, No: search(k + 1)}
		for _, x := range slices.Backward(a.Kinds) {
			var v *Expr
			if a.Value != 0 {
				v = field(e, r.Types[x-1].Field)
			}
			out = &Node{Kind: "branch", Cond: kindTest(kind, x), Yes: result(boolLiteral(true), v), No: out}
		}
		return out
	}
	q.Entry = search(0)
	return q
}

// readsAnswers reports whether p is one of the functions that answerProgram
// makes. Only these read an answer, after they find that it counts.
func (p *Program) readsAnswers() bool {
	r := p.Records[errorRecord]
	return p.Package == "errors" && slices.ContainsFunc(r.Answers, func(a ErrorAnswer) bool {
		n := len(p.Inputs)
		if a.Value != 0 {
			n--
		}
		i := slices.IndexFunc(r.Answers, func(b ErrorAnswer) bool { return a.Of == b.Of })
		return n > 0 && n <= maxWrapped && slices.Equal(p.TypeArgs, []string{a.Of}) && p.Step == nil && len(p.Callees) == 0 &&
			reflect.DeepEqual(p.Entry, answerProgram(p, i, n).Entry)
	})
}

// validateAnswers checks the layout of the answers in the record of errors.
func (r Record) validateAnswers(id string, next int) (int, error) {
	if id != errorRecord && (len(r.Answers) != 0 || r.Leaves != 0 || r.Identity != 0 || r.Message != 0) || r.Leaves < 0 || r.Leaves > len(r.Types) {
		return 0, fmt.Errorf("invalid answers in record %q", id)
	}
	seen := map[string]bool{}
	for _, a := range r.Answers {
		invalid := a.Field != next || next >= len(r.Fields) || r.Fields[next].Type != "bool" || seen[a.Of] || len(a.Kinds) == 0
		seen[a.Of] = true
		next++
		for i, k := range a.Kinds {
			invalid = invalid || k < 1 || k > len(r.Types) || i != 0 && k <= a.Kinds[i-1]
		}
		if a.Value != 0 && !invalid {
			invalid = a.Value != next || next >= len(r.Fields) || len(a.Kinds) != 1 || r.Types[a.Kinds[0]-1].Field == 0 || r.Fields[r.Types[a.Kinds[0]-1].Field].Type != r.Fields[next].Type
			next++
		}
		if invalid {
			return 0, fmt.Errorf("invalid answer for %q in record %q", a.Of, id)
		}
	}
	if r.Identity != 0 {
		if r.Identity != next || next >= len(r.Fields) || r.Fields[next].Type != "uint64" {
			return 0, fmt.Errorf("invalid identity in record %q", id)
		}
		next++
	}
	if r.Message != 0 {
		if r.Message != next || next >= len(r.Fields) || r.Fields[next].Type != "string" {
			return 0, fmt.Errorf("invalid message in record %q", id)
		}
		next++
	}
	return next, nil
}

// errorStep lowers an instruction that makes an error or asks about one. It adds
// the calls that this takes to checks.
func (l *lowering) errorStep(b *ssa.BasicBlock, j int, env bindings, checks *[]*Expr, stores []ReceiverStore) (n *Node, handled bool, err error) {
	if !l.answers() {
		return nil, false, nil
	}
	if l.errorTexts() {
		if n, err := l.textStep(b, j, env, *checks, stores); n != nil || err != nil {
			return n, true, err
		}
	}
	if n, err := l.splitEqual(b, j, env, *checks, stores); n != nil || err != nil {
		return n, true, err
	}
	if v, ok := b.Instrs[j].(*ssa.MakeInterface); ok && isError(v.Type()) && structPointer(v.X.Type()) != nil && l.wraps(v.X.Type()) && newStruct(v.X) {
		// A call has made this struct, so the pointer is not nil, but only one of
		// two paths can say so.
		if x := l.value(env, v.X); x != nil {
			if flag := l.field(x, pointerFlag); !nonNil(l.facts, flag) && !isNilHere(l.facts, flag) {
				n, err := l.split(flag, b, j, env, *checks, stores)
				return n, true, err
			}
		}
	}
	handled, err = l.errorInstruction(env, b.Instrs[j], checks)
	return nil, handled, err
}

// isNilHere reports whether a path knows that the flag of a pointer is false.
func isNilHere(facts []errorFact, flag *Expr) bool {
	return flag.Op == "const" || slices.ContainsFunc(facts, func(f errorFact) bool { return !f.nonNil && reflect.DeepEqual(f.flag, flag) })
}

func (l *lowering) errorInstruction(env bindings, inst ssa.Instruction, checks *[]*Expr) (handled bool, err error) {
	l.asked = nil
	defer func() { *checks = append(*checks, l.asked...) }()
	switch v := inst.(type) {
	case *ssa.Alloc:
		if !targetOnly(v) {
			return false, nil
		}
		if l.header != nil && l.loops == nil {
			return true, l.fail(v, "target of errors.As in a function with a loop")
		}
		if t := l.modelOf(v); t != "" {
			env[v] = l.zeroField(t, map[string]*Expr{})
		}
		return true, nil
	case *ssa.Store:
		if a, ok := v.Addr.(*ssa.Alloc); ok && targetOnly(a) {
			x := l.value(env, v.Val)
			if x == nil || env[a] == nil || x.Type != env[a].Type {
				return true, l.fail(v, "unsupported store to the target of errors.As").because(errStore)
			}
			env[a] = x
			return true, nil
		}
	case *ssa.MakeInterface:
		if a, ok := v.X.(*ssa.Alloc); ok && targetOnly(a) {
			return true, nil
		}
		if !isError(v.Type()) {
			return false, nil
		}
		if code := l.errorCode(v); code != nil {
			l.checkMethods(v, code)
			return true, l.boxError(env, v)
		}
		x := l.value(env, v.X)
		if c, ok := v.X.(*ssa.Const); ok && x == nil && c.IsNil() {
			x = l.zeroRecord(l.typ(v.X.Type()))
		}
		env[v], err = l.boxedError(env, v, l.resolve(v.X.Type()), x)
		return true, err
	case *ssa.BinOp:
		if v.Op != token.EQL && v.Op != token.NEQ || !isError(v.X.Type()) || !isError(v.Y.Type()) || nilConstant(v.X) || nilConstant(v.Y) {
			return false, nil
		}
		if e := l.codeTest(env, v); e != nil {
			env[v] = e
			return true, nil
		}
		x, to := v.X, l.errorVariable(v.Y)
		if to == nil {
			x, to = v.Y, l.errorVariable(v.X)
		}
		if to == nil {
			var equal *Expr
			if _, x, y := l.comparedErrors(env, v); x != nil {
				equal = l.equalErrors(x, y)
			}
			if equal == nil {
				return true, l.fail(v, unknownErrors).because(errIdentity)
			}
			if env[v] = equal; v.Op == token.NEQ {
				env[v] = negate(equal)
			}
			return true, nil
		}
		e := l.value(env, x)
		if e == nil {
			return true, l.fail(v, "comparison of an error that has no model")
		}
		l.readsConstants(to)
		env[v] = kindTest(l.field(e, variantKind), 1+slices.Index(l.variants.errors.vars, to))
		if v.Op == token.NEQ {
			env[v] = negate(env[v])
		}
		return true, nil
	case *ssa.Extract:
		c, ok := v.Tuple.(*ssa.Call)
		return ok && errorsFunction(c, "AsType") && env[v] != nil, nil
	case *ssa.Call:
		if errorConstructor(v.Call.StaticCallee()) {
			env[v], err = l.formatsError(env, v)
			return false, err // eraseErrorCall does the rest.
		}
		return l.errorQuestion(env, v)
	}
	return false, nil
}

// errorQuestion lowers a call of errors.Is, errors.As or errors.AsType.
func (l *lowering) errorQuestion(env bindings, c *ssa.Call) (bool, error) {
	is, as := errorsFunction(c, "Is"), errorsFunction(c, "As") || errorsFunction(c, "AsType")
	if !is && !as {
		return false, nil
	}
	e := l.value(env, c.Call.Args[0])
	if e == nil {
		return true, l.unresolvedArgument(c)
	}
	r := l.p.Records[errorRecord]
	index := func(of string) int {
		return slices.IndexFunc(r.Answers, func(a ErrorAnswer) bool { return a.Of == of })
	}
	if is {
		to := l.errorVariable(c.Call.Args[1])
		if to == nil {
			return true, l.fail(c, "errors.Is with a target that is no known package variable")
		}
		l.readsConstants(to)
		found, _, err := l.answer(index("var "+globalName(to)), []*Expr{e}, nil, c)
		env[c] = found
		return true, err
	}
	t := l.asType(c)
	if t == nil {
		return true, l.fail(c, "errors.As with a target that is not the address of a local variable")
	}
	if !types.IsInterface(t) && types.NewMethodSet(t).Lookup(nil, "Error") == nil {
		return true, l.fail(c, "errors.As that panics, because its target is no error")
	}
	i := index(types.TypeString(t, (*types.Package).Path))
	if i < 0 {
		return true, l.fail(c, "errors.As that looks for an interface")
	}
	target := asTarget(c)
	var other *Expr
	if target != nil {
		other = env[target]
	}
	found, value, err := l.answer(i, []*Expr{e}, other, c)
	if err != nil {
		return true, err
	}
	if target != nil {
		env[c], env[target] = found, value
		return true, nil
	}
	for _, use := range *c.Referrers() {
		if x, ok := use.(*ssa.Extract); !ok {
			return true, l.fail(c, "expected the results of errors.AsType")
		} else if env[x] = value; x.Index == 1 {
			env[x] = found
		} else if value == nil && len(*x.Referrers()) != 0 {
			return true, l.fail(c, "errors.AsType with a type that has no model")
		}
	}
	return true, nil
}

// formatsError returns the model of what fmt.Errorf makes in call c.
func (l *lowering) formatsError(env bindings, c *ssa.Call) (*Expr, error) {
	message, err := l.errorfText(env, c)
	if err != nil {
		return nil, err
	}
	e := l.newError(message)
	if e == nil || !l.answers() || len(l.p.Records[e.Type].Answers) == 0 {
		return e, nil
	}
	args, ok := wrappedArguments(c)
	if !ok {
		return nil, l.fail(c, "fmt.Errorf with an error and a format that Vergo cannot read")
	}
	var inner []*Expr
	for _, a := range args {
		var x *Expr
		switch a := a.(type) {
		case *ssa.ChangeInterface:
			x = l.value(env, a.X)
		case *ssa.MakeInterface:
			held := l.resolve(a.X.Type())
			for _, v := range l.variants.errors.is {
				d, _ := l.variable(v)
				if t := d.origin.held(); t != nil && types.Identical(t, held) && (!types.Identical(held, a.X.Type()) || l.canEqual(&errorOrigin{made: a}, d.origin)) {
					return nil, l.fail(c, fmt.Sprintf("fmt.Errorf that wraps an error that can be equal to the variable %s", v.Name()))
				}
			}
			of := types.Universe.Lookup("error").Type()
			value := l.value(env, a.X)
			if x = l.newError(&Expr{Op: "const", Type: "string"}); l.variants.index(of, held) != 0 {
				x = l.variant(of, held, value)
			}
			if x != nil && l.wraps(held) {
				cause := l.unwrapped(env, a, held, value)
				if cause == nil {
					return nil, l.fail(c, "fmt.Errorf that wraps an error whose Is, As or Unwrap method Vergo cannot follow")
				}
				if err := l.wrapInto(x, []*Expr{cause}, c); err != nil {
					return nil, err
				}
			}
		}
		if x == nil {
			return nil, l.fail(c, "fmt.Errorf that wraps an error without a model")
		}
		inner = append(inner, x)
	}
	return e, l.wrapInto(e, inner, c)
}

// asksOutside reports whether p, or a function that it calls, runs a method of
// an error that it got from outside.
func (p *Program) asksOutside() bool {
	return p.Erased&erasedOutside != 0 || p.Package == "errors" && len(p.Records[errorRecord].Answers) != 0 || slices.ContainsFunc(p.Callees, (*Program).asksOutside)
}

// trustsErrors reports whether p, as a root, assumes that the methods of errors
// from outside behave. A call to unknown code can return one too.
func (p *Program) trustsErrors() bool {
	return p.asksOutside() && (len(p.UnknownCalls()) != 0 || slices.ContainsFunc(p.Inputs, func(t string) bool { return p.leadsTo(t, errorRecord, map[string]bool{}) }))
}

// leadsTo reports whether a value of type t contains one of type to.
func (p *Program) leadsTo(t, to string, seen map[string]bool) bool {
	if elem, ok := listElem(t); ok {
		t = elem
	} else if _, elem, ok := mapType(t); ok {
		t = elem
	}
	if t == to || seen[t] {
		return t == to
	}
	seen[t] = true
	return slices.ContainsFunc(p.Records[t].Fields, func(f Field) bool { return p.leadsTo(f.Type, to, seen) })
}

// hasErrors reports whether errors are records in the call graph of p.
func (p *Program) hasErrors() bool {
	_, ok := p.Records[errorRecord]
	return ok || slices.ContainsFunc(p.Callees, (*Program).hasErrors)
}

// messageStep lowers a call of the Error method of x whose text only becomes
// part of another message. It panics if x is nil. Unless the path knows that it
// is not, it splits the path.
func (l *lowering) messageStep(b *ssa.BasicBlock, j int, c *ssa.Call, x *Expr, known bool, env bindings, checks []*Expr, stores []ReceiverStore) (*Node, error) {
	if known {
		if problem := l.formattedError(c.Call.Value); problem != "" {
			return nil, l.fail(c, problem)
		}
		if l.graph.message == nil {
			l.graph.message = l.errorFail(c, "call of an Error method that may panic")
		}
		return nil, nil
	}
	return l.split(kindTest(l.field(x, variantKind), 0), b, j, env, checks, stores)
}

// split goes back to instruction j of b on two paths, which know whether cond
// holds.
func (l *lowering) split(cond *Expr, b *ssa.BasicBlock, j int, env bindings, checks []*Expr, stores []ReceiverStore) (*Node, error) {
	if !l.work.charge(1+len(b.Instrs)-j, maxIRSize) {
		return nil, l.fail(b.Instrs[j], "excessive path expansion").because(errLimit)
	}
	return walkBranch(&Node{Checks: checks, ReceiverStores: stores}, cond, env, maps.Clone[bindings], func(path bindings, edge int) (*Node, error) {
		facts := l.facts
		defer func() { l.facts = facts }()
		l.facts = learnPointer(facts, cond, edge == 0)
		return l.walkTail(b, j, path, nil, nil)
	})
}
