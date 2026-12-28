package main

import (
	"go/ast"
	"go/parser"
	"go/token"
	"math/rand/v2"
	"os/exec"
	"path/filepath"
	"reflect"
	"slices"
	"sort"
	"strings"
	"testing"

	"golang.org/x/tools/go/ast/astutil"
)

// goDeclarations returns the functions, types and values of Go files, by name.
// Two functions named init would be one, so it is not for files with these.
func goDeclarations(t *testing.T, files ...string) map[string]ast.Node {
	t.Helper()
	root, err := exec.Command("go", "env", "GOROOT").Output()
	if err != nil {
		t.Fatal(err)
	}
	out := map[string]ast.Node{}
	for _, file := range files {
		f, err := parser.ParseFile(token.NewFileSet(), filepath.Join(strings.TrimSpace(string(root)), "src", filepath.FromSlash(file)), nil, parser.SkipObjectResolution)
		if err != nil {
			t.Fatal(err)
		}
		for _, d := range f.Decls {
			switch d := d.(type) {
			case *ast.FuncDecl:
				name := d.Name.Name
				if d.Recv != nil {
					of := d.Recv.List[0].Type
					if p, ok := of.(*ast.StarExpr); ok {
						of = p.X
					}
					if i, ok := of.(*ast.Ident); ok {
						name = i.Name + "." + name
					}
				}
				out[name] = d
			case *ast.GenDecl:
				for _, s := range d.Specs {
					switch s := s.(type) {
					case *ast.TypeSpec:
						out[s.Name.Name] = s
					case *ast.ValueSpec:
						for _, n := range s.Names {
							out[n.Name] = d
						}
					}
				}
			}
		}
	}
	return out
}

// goTree writes down a tree of Go code without positions, comments and
// parentheses. Parentheses only say how the tree is built.
func goTree(n ast.Node) string {
	n = astutil.Apply(n, nil, func(c *astutil.Cursor) bool {
		if p, ok := c.Node().(*ast.ParenExpr); ok {
			c.Replace(p.X)
		}
		return true
	})
	var out strings.Builder
	ast.Fprint(&out, nil, n, func(name string, value reflect.Value) bool {
		return value.Type() != reflect.TypeFor[token.Pos]() && value.Type() != reflect.TypeFor[*ast.CommentGroup]()
	})
	return out.String()
}

// requireGoSource requires that Go's source has the known declarations.
func requireGoSource(t *testing.T, found map[string]ast.Node, known map[string]string) {
	t.Helper()
	for name, declaration := range known {
		f, err := parser.ParseFile(token.NewFileSet(), "x.go", "package x\n"+declaration, parser.SkipObjectResolution)
		if err != nil {
			t.Fatal(err)
		}
		var want ast.Node = f.Decls[0]
		if d, ok := want.(*ast.GenDecl); ok && d.Tok == token.TYPE {
			want = d.Specs[0]
		}
		if found[name] == nil || goTree(found[name]) != goTree(want) {
			t.Errorf("Go's source of %s has changed", name)
		}
	}
}

func isIdent(e ast.Expr, name string) bool {
	i, ok := e.(*ast.Ident)
	return ok && i.Name == name
}

// element returns i for data[i].
func element(e ast.Expr) ast.Expr {
	if x, ok := e.(*ast.IndexExpr); ok && isIdent(x.X, "data") {
		return x.Index
	}
	return nil
}

// asPackageSort rewrites a function of slices/zsortanyfunc.go to how it is in
// sort/zsortfunc.go. It only changes the two things that the functions do with
// elements, which are comparing two and exchanging two. So if another use of data
// or cmp is left, the result is not the function in package sort.
func asPackageSort(n ast.Node) ast.Node {
	call := func(method string, args ...ast.Expr) *ast.CallExpr {
		return &ast.CallExpr{Fun: &ast.SelectorExpr{X: ast.NewIdent("data"), Sel: ast.NewIdent(method)}, Args: args}
	}
	return astutil.Apply(n, nil, func(c *astutil.Cursor) bool {
		switch n := c.Node().(type) {
		case *ast.FuncDecl:
			// [E any](data []E, ..., cmp func(a, b E) int) becomes (data lessSwap, ...).
			params := n.Type.Params
			last := len(params.List) - 1
			if n.Type.TypeParams == nil || !isIdent(params.List[last].Names[0], "cmp") || !isIdent(params.List[0].Names[0], "data") {
				return true
			}
			params.List = params.List[:last]
			params.List[0].Type = ast.NewIdent("lessSwap")
			n.Type.TypeParams = nil
		case *ast.CallExpr:
			// Calls pass cmp on as their last argument.
			f, ok := n.Fun.(*ast.Ident)
			if last := len(n.Args) - 1; ok && strings.HasSuffix(f.Name, "_func") && last >= 0 && isIdent(n.Args[last], "cmp") {
				n.Args = n.Args[:last]
			}
		case *ast.Ident:
			if name, ok := strings.CutSuffix(n.Name, "CmpFunc"); ok {
				n.Name = name + "_func"
			}
		case *ast.BinaryExpr:
			// cmp(data[i], data[j]) < 0 becomes data.Less(i, j).
			zero, isLit := n.Y.(*ast.BasicLit)
			compare, isCall := n.X.(*ast.CallExpr)
			if n.Op != token.LSS || !isLit || zero.Value != "0" || !isCall || !isIdent(compare.Fun, "cmp") || len(compare.Args) != 2 {
				return true
			}
			if i, j := element(compare.Args[0]), element(compare.Args[1]); i != nil && j != nil {
				c.Replace(call("Less", i, j))
			}
		case *ast.AssignStmt:
			// data[i], data[j] = data[j], data[i] becomes data.Swap(i, j).
			if n.Tok != token.ASSIGN || len(n.Lhs) != 2 || len(n.Rhs) != 2 {
				return true
			}
			i, j := element(n.Lhs[0]), element(n.Lhs[1])
			j2, i2 := element(n.Rhs[0]), element(n.Rhs[1])
			if i != nil && j != nil && i2 != nil && j2 != nil && goTree(i) == goTree(i2) && goTree(j) == goTree(j2) {
				c.Replace(&ast.ExprStmt{X: call("Swap", i, j)})
			}
		}
		return true
	})
}

// The library proofs in stdlib/slices/sortfunc are about slices.SortFunc and
// slices.SortStableFunc. This test shows that sort.Slice and sort.SliceStable run
// the same code: Go makes both from one template. They compare with Less(i, j)
// where package slices calls cmp(data[i], data[j]) < 0, and exchange with
// Swap(i, j). stdlib/README.md says what follows.
func TestSortSliceSource(t *testing.T) {
	sorts := goDeclarations(t, "sort/zsortfunc.go")
	any := goDeclarations(t, "slices/zsortanyfunc.go")
	if len(sorts) != len(any) || len(sorts) < 17 {
		t.Errorf("package sort has %d functions, and package slices %d", len(sorts), len(any))
	}
	for name, n := range sorts {
		other := any[strings.TrimSuffix(name, "_func")+"CmpFunc"]
		if other == nil {
			t.Errorf("package slices has no function like sort.%s", name)
		} else if goTree(asPackageSort(other)) != goTree(n) {
			t.Errorf("sort.%s is not the same code as in package slices", name)
		}
	}

	// What these functions use from the other files.
	sortFiles := goDeclarations(t, "sort/sort.go", "sort/slice.go")
	slicesFiles := goDeclarations(t, "slices/sort.go", "slices/zsortordered.go")
	for _, name := range []string{"sortedHint", "unknownHint", "increasingHint", "decreasingHint", "xorshift", "xorshift.Next"} {
		if sortFiles[name] == nil || slicesFiles[name] == nil || goTree(sortFiles[name]) != goTree(slicesFiles[name]) {
			t.Errorf("%s is not the same in both packages", name)
		}
	}

	// How the four functions start them. The two forms of nextPowerOfTwo give the
	// same number, because bits.Len is never negative.
	requireGoSource(t, sortFiles, map[string]string{
		"nextPowerOfTwo": `func nextPowerOfTwo(length int) uint {
			shift := uint(bits.Len(uint(length)))
			return uint(1 << shift)
		}`,
		"lessSwap": `type lessSwap struct {
			Less func(i, j int) bool
			Swap func(i, j int)
		}`,
		"Slice": `func Slice(x any, less func(i, j int) bool) {
			rv := reflectlite.ValueOf(x)
			swap := reflectlite.Swapper(x)
			length := rv.Len()
			limit := bits.Len(uint(length))
			pdqsort_func(lessSwap{less, swap}, 0, length, limit)
		}`,
		"SliceStable": `func SliceStable(x any, less func(i, j int) bool) {
			rv := reflectlite.ValueOf(x)
			swap := reflectlite.Swapper(x)
			stable_func(lessSwap{less, swap}, rv.Len())
		}`,
	})
	requireGoSource(t, slicesFiles, map[string]string{
		"nextPowerOfTwo": `func nextPowerOfTwo(length int) uint {
			return 1 << bits.Len(uint(length))
		}`,
		"SortFunc": `func SortFunc[S ~[]E, E any](x S, cmp func(a, b E) int) {
			n := len(x)
			pdqsortCmpFunc(x, 0, n, bits.Len(uint(n)), cmp)
		}`,
		"SortStableFunc": `func SortStableFunc[S ~[]E, E any](x S, cmp func(a, b E) int) {
			stableCmpFunc(x, len(x), cmp)
		}`,
	})
}

// Since they run the same code, they also leave equal elements in the same order.
func TestSortSliceMatchesSortFunc(t *testing.T) {
	type item struct{ key, place int }
	compare := func(a, b item) int { return a.key - b.key }
	r := rand.New(rand.NewPCG(1, 2))
	for n := range 400 {
		for _, keys := range []int{1, 3, n/2 + 1, 1 << 30} {
			list := make([]item, n)
			for i := range list {
				list[i] = item{r.IntN(keys), i}
			}
			if n%3 == 0 {
				slices.SortFunc(list[:n/2], compare)
			}
			a, b := slices.Clone(list), slices.Clone(list)
			sort.Slice(a, func(i, j int) bool { return a[i].key < a[j].key })
			slices.SortFunc(b, compare)
			if !slices.Equal(a, b) {
				t.Fatalf("sort.Slice and slices.SortFunc differ on %v", list)
			}
			a, b = slices.Clone(list), slices.Clone(list)
			sort.SliceStable(a, func(i, j int) bool { return a[i].key < a[j].key })
			slices.SortStableFunc(b, compare)
			if !slices.Equal(a, b) {
				t.Fatalf("sort.SliceStable and slices.SortStableFunc differ on %v", list)
			}
		}
	}
}
