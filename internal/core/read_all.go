package core

import (
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// io.ReadAll fills blocks of growing size and joins them. For a reader of bytes
// or a string in memory, the result is what the reader has left. A copy calls the
// function below instead. A named assumption, readAllTrust, says that it does the
// same. Read stores to no field if nothing is left.
// The targets io-read-all-bytes and io-read-all-strings in stdlib support this. With
// a limit, io-read-limited-bytes and io-read-limited-strings do.
const readAllSource = `package reader

import from "reader"

func readRest(r *from.Reader) ([]byte, error) {
	out := []byte{}
	if r.i < int64(len(r.s)) {
		out = append(out, r.s[r.i:]...)
		r.prevRune = -1
		r.i = int64(len(r.s))
	}
	return out, nil
}
`

const readStand = "readRest"

// readBody is the method Read that readRest stands for.
const readBody = `{
	if r.i >= int64(len(r.s)) {
		return 0, io.EOF
	}
	r.prevRune = -1
	n = copy(b, r.s[r.i:])
	r.i += int64(n)
	return
}`

// memoryReader returns bytes.Reader or strings.Reader if t points to one.
func memoryReader(t types.Type) *types.Named {
	named := pointedStruct(t)
	if named == nil {
		return nil
	}
	switch named.String() {
	case "bytes.Reader", "strings.Reader":
		return named
	}
	return nil
}

// readTrust says which function that reads from a reader f stands for.
func readTrust(f *ssa.Function) erasedOperations {
	name, _, _ := strings.Cut(f.Name(), "_")
	switch {
	case f.Pkg == nil:
		return 0
	case name == readStand && (f.Pkg.Pkg.Path() == "bytes" || f.Pkg.Pkg.Path() == "strings"), name == restStand:
		return erasedReadAll
	case name == limitedStand:
		return erasedReadLimited
	case name == structStand:
		return erasedReadStruct
	}
	return 0
}

// readAll copies io.ReadAll(r) for a reader with a known type, or returns nil.
func (u *copyUnit) readAll(x *ast.CallExpr) ast.Expr {
	f := staticFunction(u.src.info, callee(x))
	if f == nil || f.FullName() != "io.ReadAll" || len(x.Args) != 1 {
		return nil
	}
	reader := memoryReader(u.behind(x.Args[0]))
	if reader == nil {
		return nil
	}
	stand := u.c.table.readFunction(u.c.fset, reader)
	if stand == nil {
		u.fail(x.Pos(), "io.ReadAll of this Go release")
	}
	call := *x
	call.Args = []ast.Expr{u.pointerIn(x.Args[0])}
	fn, args, _ := u.bindCopy(&functionValue{code: u.c.declared(stand, nil, nil, x.Pos())}, &call)
	out := &ast.CallExpr{Fun: fn, Lparen: x.Lparen, Args: args, Rparen: x.Rparen}
	u.retype(x, out)
	return out
}

// readFunction returns readRest for a reader, or nil if its method Read is not
// the known one.
func (t *sourceTable) readFunction(fset *token.FileSet, reader *types.Named) *types.Func {
	from := reader.Obj().Pkg()
	if f, ok := t.readers[from]; ok {
		return f
	}
	if t.readers == nil {
		t.readers = map[*types.Package]*types.Func{}
	}
	t.readers[from] = nil
	read, _, _ := types.LookupFieldOrMethod(types.NewPointer(reader), true, from, "Read")
	method, ok := read.(*types.Func)
	if !ok {
		return nil
	}
	if _, decl := t.declaration(method); decl == nil || sourceKey(decl.Body) != builderKey(readBody) {
		return nil
	}
	file, err := parser.ParseFile(fset, "vergo-reader.go", strings.ReplaceAll(readAllSource, "reader", from.Path()), parser.SkipObjectResolution)
	if err != nil {
		return nil
	}
	info := newInfo()
	// The path is that of the real package, so the function can use its fields.
	pkg, err := (&types.Config{Importer: packageImporter{from.Path(): from}}).Check(from.Path(), fset, []*ast.File{file}, info)
	if err != nil {
		return nil
	}
	t.packages[pkg] = &packageSource{info: info, syntax: []*ast.File{file}}
	t.readers[from] = pkg.Scope().Lookup(readStand).(*types.Func)
	return t.readers[from]
}

func newInfo() *types.Info {
	return &types.Info{
		Types: map[ast.Expr]types.TypeAndValue{}, Defs: map[*ast.Ident]types.Object{}, Uses: map[*ast.Ident]types.Object{},
		Implicits: map[ast.Node]types.Object{}, Selections: map[*ast.SelectorExpr]*types.Selection{},
		Instances: map[*ast.Ident]types.Instance{}, FileVersions: map[*ast.File]string{},
	}
}
