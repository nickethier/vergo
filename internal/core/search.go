package core

import (
	_ "embed"
	"encoding/hex"
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"
)

//go:embed Search.lean
var searchSupport string

//go:embed TextSearch.lean
var textSearchSupport string

// TrustedModule returns the source of a module with the definitions that Vergo
// trusts for a search or for a function of package math. A contract imports it to
// prove Go's own code against the same definitions, unless its model already
// contains them.
func TrustedModule(name string) (string, bool) {
	switch name {
	case "Search":
		return searchSupport, true
	case "TextSearch":
		return textSearchSupport, true
	case "FloatArith":
		// A model that only compares numbers has the definitions this one needs.
		return "import Model\n" + floatArithSupport, true
	}
	return "", false
}

// Searches for one byte in a string. Go implements both in assembly on most
// platforms, so there is no source to translate. Vergo trusts their documented
// results instead, and reports that as an assumption.
var byteSearches = map[string]string{
	"IndexByteString": "index-byte",
	"CountString":     "count-byte",
}

var byteSearchDefinitions = map[string]string{
	"index-byte": "Vergo.indexByte",
	"count-byte": "Vergo.countByte",
}

// textSearch is a call of strings.Index for a constant text of two or more
// bytes, or for one that is not a constant. Go chooses one of several algorithms
// by the processor and the length of both strings, and some are written in
// assembly. Vergo trusts the documented result of the whole function, and
// reports that as an assumption. An empty text is at position 0.
const textSearch = "index-text"

// textSearchCall reports whether f is the body of strings.Index, and text a
// constant for which it is trusted.
func textSearchCall(f *ssa.Function, args []*Expr) bool {
	return isTextSearch(f) && len(args) == 2 && longerText(args[1])
}

func isTextSearch(f *ssa.Function) bool {
	return f != nil && f.Pkg != nil && f.Pkg.Pkg.Path() == "internal/stringslite" && f.Pkg.Func("Index") == f
}

func variableText(e *Expr) bool { return e != nil && e.Op != "const" && e.Type == "string" }

func longerText(e *Expr) bool {
	return e != nil && e.Op == "const" && e.Type == "string" && len(e.Value) >= 4 // two hexadecimal digits for a byte
}

func byteSearch(op string) bool { return byteSearchDefinitions[op] != "" }

func byteSearchCall(f *ssa.Function) string {
	if f == nil || f.Pkg == nil || f.Pkg.Pkg.Path() != "internal/bytealg" || f.Pkg.Func(f.Name()) != f {
		return ""
	}
	return byteSearches[f.Name()]
}

// searchCall lowers a call of a trusted search.
func (l *lowering) searchCall(env bindings, c *ssa.Call) *Expr {
	f := c.Call.StaticCallee()
	op := byteSearchCall(f)
	if f != nil && f.Name() == "Index" && len(c.Call.Args) == 2 {
		s, text := l.value(env, c.Call.Args[0]), l.value(env, c.Call.Args[1])
		if s != nil && s.Type == "string" && (textSearchCall(f, []*Expr{s, text}) || isTextSearch(f) && variableText(text)) {
			l.p.Erased |= erasedTextSearch
			return &Expr{Op: textSearch, Type: "int", Args: []*Expr{s, text}}
		}
	}
	if op == "" || len(c.Call.Args) != 2 || l.typ(c.Type()) != "int" {
		return nil
	}
	s, b := l.value(env, c.Call.Args[0]), l.value(env, c.Call.Args[1])
	if s == nil || b == nil || s.Type != "string" || b.Type != "uint8" {
		return nil
	}
	l.p.Erased |= erasedSearch
	return &Expr{Op: op, Type: "int", Args: []*Expr{s, b}}
}

// searchBytes is the evaluator's version of a trusted byte search.
func searchBytes(op string, s []uint64, b uint64) uint64 {
	if op == "index-byte" {
		return uint64(slices.Index(s, b)) // -1 becomes the word of a negative int.
	}
	n := uint64(0)
	for _, x := range s {
		if x == b {
			n++
		}
	}
	return n
}

// A call such as strings.Index(s, ",") reaches a loop only for a longer
// separator. folding follows a function for fixed values of some parameters, and
// finds the constants and the blocks that this leaves.
type folding struct {
	values    map[ssa.Value]constant.Value
	static    func(ssa.Value) constant.Value // finds constants in package variables, if set
	reachable map[*ssa.BasicBlock]bool
}

func (f *folding) value(v ssa.Value) constant.Value {
	if c, ok := v.(*ssa.Const); ok {
		return c.Value
	}
	return f.values[v]
}

func foldFunction(f *ssa.Function, fixed []*Expr, static func(ssa.Value) constant.Value) *folding {
	fold := &folding{values: map[ssa.Value]constant.Value{}, static: static}
	for i, e := range fixed {
		if e != nil {
			fold.values[f.Params[i]] = constantValue(e)
		}
	}
	// Each pass can rule out more edges into a phi than the one before.
	for blocks := len(f.Blocks) + 1; ; blocks = len(fold.reachable) {
		if fold.pass(f); len(fold.reachable) == blocks {
			return fold
		}
	}
}

// constantValue returns nil for a constant that folding does not follow.
func constantValue(e *Expr) constant.Value {
	switch {
	case e.Op != "const":
	case e.Type == "string":
		if s, err := hex.DecodeString(e.Value); err == nil {
			return constant.MakeString(string(s))
		}
	case number(e.Type):
		if c := constant.MakeFromLiteral(strings.TrimPrefix(e.Value, "-"), token.INT, 0); c.Kind() == constant.Int {
			if strings.HasPrefix(e.Value, "-") {
				c = constant.UnaryOp(token.SUB, c, 0)
			}
			return c
		}
	}
	return nil
}

func (f *folding) pass(fn *ssa.Function) {
	fold := &folding{f.values, f.static, map[*ssa.BasicBlock]bool{}}
	// A definition dominates its uses, so every path to a use has visited it.
	pending := []*ssa.BasicBlock{fn.Blocks[0]}
	for len(pending) > 0 {
		b := pending[len(pending)-1]
		pending = pending[:len(pending)-1]
		if fold.reachable[b] {
			continue
		}
		fold.reachable[b] = true
		for _, inst := range b.Instrs {
			if v, ok := inst.(ssa.Value); ok {
				c := f.instruction(inst)
				if c == nil && f.static != nil {
					c = f.static(v)
				}
				if c != nil {
					fold.values[v] = c
				}
			}
		}
		if branch, ok := b.Instrs[len(b.Instrs)-1].(*ssa.If); ok {
			if c := fold.value(branch.Cond); c != nil {
				taken := b.Succs[1]
				if constant.BoolVal(c) {
					taken = b.Succs[0]
				}
				pending = append(pending, taken)
				continue
			}
		}
		pending = append(pending, b.Succs...)
	}
	f.reachable = fold.reachable
}

// instruction evaluates the operations that select a path by the length of a
// constant string, by its bytes or by a constant number. A phi uses the blocks
// that the previous pass could reach, which include all that this one can.
func (f *folding) instruction(inst ssa.Instruction) constant.Value {
	switch v := inst.(type) {
	case *ssa.Call:
		if b, ok := v.Call.Value.(*ssa.Builtin); ok && b.Name() == "len" {
			if s := f.value(v.Call.Args[0]); s != nil && s.Kind() == constant.String {
				return constant.MakeInt64(int64(len(constant.StringVal(s))))
			}
		}
	case *ssa.BinOp:
		x, y := f.value(v.X), f.value(v.Y)
		if x == nil || y == nil || x.Kind() != y.Kind() || x.Kind() != constant.Int && x.Kind() != constant.String {
			return nil
		}
		switch v.Op {
		case token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ:
			return constant.MakeBool(constant.Compare(x, v.Op, y))
		}
		if x.Kind() != constant.Int {
			return nil
		}
		var c constant.Value
		switch v.Op {
		case token.ADD, token.SUB, token.MUL:
			c = constant.BinaryOp(x, v.Op, y)
		case token.SHL:
			if n, ok := constant.Uint64Val(y); ok && n < 64 {
				c = constant.Shift(x, v.Op, uint(n))
			}
		}
		if c != nil && holds(v.Type(), c) {
			return c
		}
	case *ssa.Phi:
		var same constant.Value
		for i, e := range v.Edges {
			if e == v || f.reachable != nil && !f.reachable[v.Block().Preds[i]] {
				continue // A loop that keeps the value adds nothing new.
			}
			c := f.value(e)
			if c == nil || same != nil && (same.Kind() != c.Kind() || !constant.Compare(same, token.EQL, c)) {
				return nil
			}
			same = c
		}
		return same
	case *ssa.Convert:
		if c := f.value(v.X); c != nil && c.Kind() == constant.Int && holds(v.Type(), c) {
			return c
		}
	case *ssa.Index:
		s, i := f.value(v.X), f.value(v.Index)
		if s != nil && i != nil && s.Kind() == constant.String {
			if n, ok := constant.Int64Val(i); ok && n >= 0 && n < int64(len(constant.StringVal(s))) {
				return constant.MakeInt64(int64(constant.StringVal(s)[n]))
			}
		}
	}
	return nil
}

// folded is the expression of a folded value.
func (l *lowering) folded(v ssa.Value) *Expr {
	if l.fold == nil {
		return nil
	}
	c := l.fold.values[v]
	if c == nil {
		return nil
	}
	switch t := l.typ(v.Type()); {
	case c.Kind() == constant.Bool && t == "bool":
		return &Expr{Op: "const", Type: t, Value: strconv.FormatBool(constant.BoolVal(c))}
	case c.Kind() == constant.Int && number(t):
		return &Expr{Op: "const", Type: t, Value: c.ExactString()}
	}
	return nil
}

// holds reports whether every target can store the integer c in type t.
func holds(t types.Type, c constant.Value) bool {
	b, ok := t.Underlying().(*types.Basic)
	if !ok || b.Info()&types.IsInteger == 0 {
		return false
	}
	bits := 8 * int(types.SizesFor("gc", "386").Sizeof(b))
	if b.Info()&types.IsUnsigned != 0 {
		return constant.Sign(c) >= 0 && constant.BitLen(c) <= bits
	}
	return constant.BitLen(c) < bits
}

func loopHeaders(f *ssa.Function) (headers []*ssa.BasicBlock) {
	for _, b := range f.Blocks {
		for _, s := range b.Succs {
			if s.Dominates(b) && !slices.Contains(headers, s) {
				headers = append(headers, s)
			}
		}
	}
	return headers
}

// searchesText reports whether f, or a function that it can call, gets a text
// for a trusted search from the fixed arguments.
func searchesText(f *ssa.Function, fixed []*Expr, depth int) bool {
	if textSearchCall(f, fixed) {
		return true
	}
	if f == nil || f.Pkg == nil || f.Synthetic != "" || f.Signature.Recv() != nil || f.Signature.Variadic() ||
		f.Signature.TypeParams().Len() != 0 || depth > 8 || !slices.ContainsFunc(fixed, longerText) {
		return false
	}
	buildPackage(f.Pkg)
	if len(f.Blocks) == 0 || len(fixed) != len(f.Params) {
		return false
	}
	fold := foldFunction(f, fixed, nil)
	for b := range fold.reachable {
		for _, inst := range b.Instrs {
			if c, ok := inst.(*ssa.Call); ok && searchesText(c.Call.StaticCallee(), fold.constants(&c.Call), depth+1) {
				return true
			}
		}
	}
	return false
}

// foldsLoops reports whether the fixed arguments let every call avoid a loop of
// f, or of a function that f can call.
func foldsLoops(f *ssa.Function, fixed []*Expr, depth int) bool {
	if f == nil || f.Pkg == nil || f.Synthetic != "" || f.Signature.Recv() != nil || f.Signature.Variadic() ||
		f.Signature.TypeParams().Len() != 0 || depth > 8 {
		return false
	}
	buildPackage(f.Pkg) // Its functions have no parameters before this.
	if len(f.Blocks) == 0 || len(fixed) != len(f.Params) {
		return false
	}
	fold := foldFunction(f, fixed, nil)
	if headers := loopHeaders(f); len(headers) != 0 && !slices.ContainsFunc(headers, func(b *ssa.BasicBlock) bool { return fold.reachable[b] }) {
		return true
	}
	for _, b := range f.Blocks {
		for _, inst := range b.Instrs {
			c, ok := inst.(*ssa.Call)
			if !ok {
				continue
			}
			g := c.Call.StaticCallee()
			if fold.reachable[b] && foldsLoops(g, fold.constants(&c.Call), depth+1) || !fold.reachable[b] && hasLoop(g) {
				return true
			}
		}
	}
	return false
}

// foldsLoops remembers the answer for each function and key, which stands for
// the fixed arguments.
func (e *errorSources) foldsLoops(f *ssa.Function, fixed []*Expr, key string) bool {
	c := fixedCall{f, key}
	answer, ok := e.loops[c]
	if !ok {
		answer = foldsLoops(f, fixed, 0)
		e.loops[c] = answer
	}
	return answer
}

type fixedCall struct {
	f   *ssa.Function
	key string
}

func hasLoop(f *ssa.Function) bool {
	if f != nil && f.Origin() != nil {
		f = f.Origin()
	}
	if f == nil || f.Pkg == nil {
		return false
	}
	buildPackage(f.Pkg)
	return len(loopHeaders(f)) != 0
}

// constants returns the constant arguments of a call.
func (f *folding) constants(c *ssa.CallCommon) []*Expr {
	fixed := make([]*Expr, len(c.Args))
	for i, a := range c.Args {
		c := f.value(a)
		if c == nil {
			continue
		}
		t := primitive(a.Type())
		if c.Kind() == constant.String && t == "string" {
			fixed[i] = &Expr{Op: "const", Type: t, Value: hex.EncodeToString([]byte(constant.StringVal(c)))}
		} else if c.Kind() == constant.Int && number(t) {
			fixed[i] = &Expr{Op: "const", Type: t, Value: c.ExactString()}
		}
	}
	return fixed
}

// replaced reports whether calls of f know its parameter i, so that the model
// has no input for it or only a position in a table.
func (g *graph) replaced(f *ssa.Function, i int) bool {
	x := f.Params[i]
	fixed := g.fixed[f]
	return fixed != nil && fixed[i] != nil || g.functions[f][i] != nil || g.statics[x] != nil || g.refs[x] != nil
}

// fixedCall lowers f for the constants among args. The result has no
// parameter for them, since its body holds only for those values.
func (l *lowering) fixedCall(f *ssa.Function, c *ssa.Call, args []*Expr) (id int, rest []*Expr, ok bool, err error) {
	fixed := make([]*Expr, max(len(args), len(f.Params))) // The last argument can be left out.
	key := f.String()
	functions, statics, refs := map[int]*ssa.Function{}, map[int]*staticArg{}, map[int]*staticRef{}
	codes, lent := map[int]types.Type{}, map[int]bool{}
	for i, a := range args {
		if a == nil {
			if g := l.knownFunction(c.Call.Args[i]); g != nil {
				functions[i] = g
				key += fmt.Sprintf(" %d:%s", i, g)
			} else {
				statics[i] = l.staticArgument(c.Call.Args[i])
				key += fmt.Sprintf(" %d:%s", i, l.graph.errors.dataKey(statics[i].value, len(statics[i].from) != 0))
			}
		} else if l.ignoredArgument(c, i) {
			rest = append(rest, a) // The place of a parameter, not a value to follow.
		} else if l.lends(c, i) != nil {
			lent[i] = true
			key += fmt.Sprintf(" %d:part", i)
			rest = append(rest, a)
		} else if ref, _ := l.refArgument(nil, c.Call.Args[i]); ref != nil {
			refs[i] = ref
			key += fmt.Sprintf(" %d:%s", i, l.graph.errors.dataKey(ref.table, len(ref.from) != 0))
			rest = append(rest, a)
		} else if code := l.errorCode(c.Call.Args[i]); code != nil {
			codes[i] = code
			key += fmt.Sprintf(" %d:%s", i, code)
			rest = append(rest, a)
		} else if constantValue(a) != nil {
			fixed[i] = a
			key += fmt.Sprintf(" %d:%s:%s", i, a.Type, a.Value)
		} else {
			rest = append(rest, a)
		}
	}
	special := len(functions)+len(statics)+len(refs)+len(codes)+len(lent) != 0
	for i, a := range fixed {
		special = special || a != nil && number(a.Type) && indexesField(f, i, 0)
	}
	if !special && (len(rest) == len(args) || callsDirectly(f, f) || !l.graph.errors.foldsLoops(f, fixed, key) && !searchesText(f, fixed, 0) && !l.graph.returnsCodes(f) && !l.graph.computesArray(f, fixed, 0)) {
		return 0, nil, false, nil
	}
	if id, ok := l.fixedCallees[key]; ok {
		return id, rest, true, nil
	}
	if l.graph.active[f] {
		if special {
			return 0, nil, true, fmt.Errorf("%s: recursive call with a function or a package variable as argument", f)
		}
		return 0, nil, false, nil
	}
	if len(functions) != 0 {
		if l.graph.functions == nil {
			l.graph.functions = map[*ssa.Function]map[int]*ssa.Function{}
		}
		l.graph.functions[f] = functions
		defer delete(l.graph.functions, f)
	}
	if len(statics) != 0 {
		buildPackage(f.Pkg)
		if l.graph.statics == nil {
			l.graph.statics = map[ssa.Value]*staticArg{}
		}
		for i, s := range statics {
			l.graph.statics[f.Params[i]] = s
			defer delete(l.graph.statics, f.Params[i])
		}
	}
	if len(refs) != 0 {
		buildPackage(f.Pkg)
		if l.graph.refs == nil {
			l.graph.refs = map[ssa.Value]*staticRef{}
		}
		for i, r := range refs {
			l.graph.refs[f.Params[i]] = r
			defer delete(l.graph.refs, f.Params[i])
		}
	}
	if len(lent) != 0 {
		if l.graph.lent == nil {
			l.graph.lent = map[*ssa.Parameter]bool{}
		}
		for i := range lent {
			l.graph.lent[f.Params[i]] = true
			defer delete(l.graph.lent, f.Params[i])
		}
	}
	if len(codes) != 0 {
		buildPackage(f.Pkg)
		if l.graph.codeParams == nil {
			l.graph.codeParams = map[ssa.Value]types.Type{}
		}
		for i, code := range codes {
			l.graph.codeParams[f.Params[i]] = code
			defer delete(l.graph.codeParams, f.Params[i])
		}
	}
	if l.graph.fixed == nil {
		l.graph.fixed = map[*ssa.Function][]*Expr{}
	}
	l.graph.fixed[f] = fixed
	defer delete(l.graph.fixed, f)
	p, err := l.lower(f, false)
	if err != nil {
		return 0, nil, true, err
	}
	id = len(l.p.Callees)
	l.p.Callees = append(l.p.Callees, p)
	if l.fixedCallees == nil {
		l.fixedCallees = map[string]int{}
	}
	l.fixedCallees[key] = id
	return id, rest, true, nil
}

// indexText is the evaluator's version of a trusted text search.
func indexText(s, text []uint64) uint64 {
	for i := range len(s) + 1 {
		if len(text) <= len(s)-i && slices.Equal(s[i:i+len(text)], text) {
			return uint64(i)
		}
	}
	return ^uint64(0) // -1
}

func (p *Program) textSearchAssumption(path string) string {
	if visitExpressions(p, func(e *Expr) bool { return e.Op == textSearch && variableText(e.Args[1]) }) {
		return path + variableTextTrust
	}
	return path + textSearchTrust
}

func searchAssumption(path string) string { return path + searchTrust }
