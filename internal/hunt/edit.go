package main

import (
	"cmp"
	"errors"
	"fmt"
	"go/ast"
	"go/format"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"os"
	"path"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
)

func newFiles() *token.FileSet { return token.NewFileSet() }

// fileText returns the file of a function. The function starts in line 2.
func fileText(src string) string {
	var paths []string
	for _, p := range []string{"bytes", "cmp", "context", "crypto/sha256", "crypto/subtle", "encoding/binary", "encoding/hex", "errors", "fmt", "io", "maps", "math", "math/bits", "path", "slices", "sort", "strconv", "strings", "time", "unicode", "unicode/utf8"} {
		if regexp.MustCompile(`\b` + path.Base(p) + `\.`).MatchString(src) {
			paths = append(paths, fmt.Sprintf("%q", p))
		}
	}
	if len(paths) == 0 {
		return "package p\n" + src
	}
	return "package p; import (" + strings.Join(paths, "; ") + ")\n" + src
}

// writePackage writes functions as a module. Function i is in the file fi.go.
func writePackage(dir string, srcs []string) error {
	files := map[string]string{"go.mod": "module x\n\ngo 1.26\n", "prelude.go": prelude}
	for i, src := range srcs {
		files[fmt.Sprintf("f%d.go", i)] = fileText(src)
	}
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return err
	}
	for name, text := range files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o600); err != nil {
			return err
		}
	}
	return nil
}

// tree is the syntax of one function. Its offsets count from the start of the source.
type tree struct {
	src  string
	f    *ast.FuncDecl
	info *types.Info
	errs []typeError
	base int
}

type typeError struct {
	at  int
	msg string
}

func (t *tree) from(n ast.Node) int { return int(n.Pos()) - t.base }
func (t *tree) to(n ast.Node) int   { return int(n.End()) - t.base }
func (t *tree) text(n ast.Node) string {
	return t.src[t.from(n):t.to(n)]
}

// checker finds the type errors of functions. It assumes the smaller word size,
// so that what it accepts compiles for both.
type checker struct{ importer types.Importer }

func newChecker() *checker { return &checker{importer.Default()} }

// check parses and checks functions with different names.
func (c *checker) check(srcs []string) ([]*tree, *types.Package, error) {
	files := newFiles()
	first, err := parser.ParseFile(files, "prelude.go", prelude, parser.SkipObjectResolution)
	if err != nil {
		return nil, nil, err
	}
	info := &types.Info{Types: map[ast.Expr]types.TypeAndValue{}, Uses: map[*ast.Ident]types.Object{}, Defs: map[*ast.Ident]types.Object{}}
	syntax := []*ast.File{first}
	trees := make([]*tree, len(srcs))
	byFile := map[*token.File]*tree{}
	for i, src := range srcs {
		text := fileText(src)
		f, err := parser.ParseFile(files, fmt.Sprintf("f%d.go", i), text, parser.SkipObjectResolution)
		if err != nil {
			return nil, nil, fmt.Errorf("%w\n%s", err, src)
		}
		file := files.File(f.Pos())
		trees[i] = &tree{src: src, f: f.Decls[len(f.Decls)-1].(*ast.FuncDecl), info: info, base: file.Base() + len(text) - len(src)}
		byFile[file] = trees[i]
		syntax = append(syntax, f)
	}
	var broken error
	cfg := types.Config{Importer: c.importer, Sizes: types.SizesFor("gc", "386"), Error: func(err error) {
		var e types.Error
		if errors.As(err, &e) {
			if t := byFile[files.File(e.Pos)]; t != nil {
				t.errs = append(t.errs, typeError{int(e.Pos) - t.base, e.Msg})
				return
			}
		}
		broken = err
	}}
	pkg, _ := cfg.Check("x", files, syntax, info)
	return trees, pkg, broken
}

// settle deletes what does not compile, until the rest does. A function that
// has nothing left becomes empty.
func (c *checker) settle(srcs []string) ([]string, error) {
	srcs = slices.Clone(srcs)
	todo := make([]int, len(srcs))
	for i := range todo {
		todo[i] = i
	}
	for range 60 {
		todo = slices.DeleteFunc(todo, func(i int) bool { return srcs[i] == "" })
		if len(todo) == 0 {
			return srcs, nil
		}
		part := make([]string, len(todo))
		for k, i := range todo {
			part[k] = rename(srcs[i], fmt.Sprintf("F%d", i))
		}
		trees, _, err := c.check(part)
		if err != nil {
			return nil, err
		}
		var left []int
		for k, i := range todo {
			if t := trees[k]; len(t.errs) != 0 {
				srcs[i] = rename(t.fixed(), nameOf(srcs[i]))
				left = append(left, i)
			}
		}
		todo = left
	}
	for _, i := range todo {
		srcs[i] = ""
	}
	return srcs, nil
}

var functionName = regexp.MustCompile(`^func (\w+)`)

func rename(src, name string) string { return functionName.ReplaceAllString(src, "func "+name) }

func nameOf(src string) string {
	if m := functionName.FindStringSubmatch(src); m != nil {
		return m[1]
	}
	return ""
}

type edit struct {
	from, to int
	text     string
}

// apply makes the edits that do not overlap an earlier one, or returns "".
func (t *tree) apply(edits ...edit) string {
	slices.SortStableFunc(edits, func(a, b edit) int { return cmp.Or(a.from-b.from, b.to-a.to) })
	var b strings.Builder
	at := 0
	for _, e := range edits {
		if e.from < at {
			continue
		}
		b.WriteString(t.src[at:e.from] + e.text)
		at = e.to
	}
	b.WriteString(t.src[at:])
	out, err := format.Source([]byte(b.String()))
	if err != nil {
		return ""
	}
	return blankLines.ReplaceAllString(string(out), "\n")
}

var blankLines = regexp.MustCompile(`\n(\s*\n)+`)

// fixed removes the cause of each type error.
func (t *tree) fixed() string {
	var edits []edit
	for _, e := range t.errs {
		if fix, ok := t.fix(e); ok {
			edits = append(edits, fix)
		}
	}
	if len(edits) == 0 {
		return ""
	}
	return t.apply(edits...)
}

func (t *tree) fix(e typeError) (edit, bool) {
	s := t.statement(e.at)
	if s == nil {
		return edit{}, false
	}
	if strings.HasPrefix(e.msg, "declared and not used") {
		if fix, ok := t.blank(e.at); ok {
			return fix, true
		}
	}
	if l, ok := s.(*ast.LabeledStmt); ok && strings.HasPrefix(e.msg, "label ") {
		return edit{t.from(l), t.from(l.Stmt), ""}, true
	}
	if r, ok := s.(*ast.ReturnStmt); ok {
		if fix, ok := t.simplest(r, func(n ast.Expr) bool { return t.from(n) <= e.at && e.at < t.to(n) }); ok {
			return fix, true
		}
	}
	return t.remove(s)
}

// blank replaces the unused variable at an offset in the statement that declares it.
func (t *tree) blank(at int) (fix edit, ok bool) {
	names := func(xs ...ast.Expr) (string, bool) {
		var out []string
		used := false
		for _, x := range xs {
			if x == nil {
				continue
			}
			text := t.text(x)
			if t.from(x) == at {
				text = "_"
			}
			used = used || text != "_"
			out = append(out, text)
		}
		return strings.Join(out, ", "), used
	}
	ast.Inspect(t.f, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.TypeSwitchStmt:
			if a, is := n.Assign.(*ast.AssignStmt); is && t.from(a) == at {
				fix, ok = edit{t.from(a), t.from(a.Rhs[0]), ""}, true
				return false
			}
		case *ast.AssignStmt:
			if n.Tok == token.DEFINE && slices.ContainsFunc(n.Lhs, func(x ast.Expr) bool { return t.from(x) == at }) {
				text, used := names(n.Lhs...)
				op := " = "
				if used {
					op = " := "
				}
				fix, ok = edit{t.from(n), t.from(n.Rhs[0]), text + op}, true
			}
		case *ast.RangeStmt:
			if n.Key != nil && t.from(n.Key) == at || n.Value != nil && t.from(n.Value) == at {
				text, used := names(n.Key, n.Value)
				if text += " := "; !used {
					text = ""
				}
				fix, ok = edit{t.from(n.Key), int(n.Range) - t.base, text}, true
			}
		}
		return !ok
	})
	return fix, ok
}

// statements lists what can be deleted: all but the last return statement and
// the parts of the head of another statement.
func (t *tree) statements() []ast.Stmt {
	var out []ast.Stmt
	ast.Inspect(t.f.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.BlockStmt:
			out = append(out, n.List...)
		case *ast.CaseClause:
			out = append(out, n.Body...)
		}
		return true
	})
	return out
}

func (t *tree) last() ast.Stmt { return t.f.Body.List[len(t.f.Body.List)-1] }

// statement returns the innermost statement around an offset.
func (t *tree) statement(at int) ast.Stmt {
	var out ast.Stmt
	for _, s := range t.statements() {
		if t.from(s) <= at && at < t.to(s) && (out == nil || t.to(s)-t.from(s) <= t.to(out)-t.from(out)) {
			out = s
		}
	}
	return out
}

// remove deletes a statement and the comment behind it.
func (t *tree) remove(s ast.Stmt) (edit, bool) {
	if s == t.last() {
		return edit{}, false
	}
	return edit{t.from(s), t.lineEnd(s), ""}, true
}

func (t *tree) lineEnd(s ast.Stmt) int {
	to := t.to(s)
	line, _, _ := strings.Cut(t.src[to:], "\n")
	if strings.HasPrefix(strings.TrimSpace(line), "//") {
		to += len(line)
	}
	return to
}

// simplest takes out the operand of a return statement that a test selects, or
// replaces the only one of a result.
func (t *tree) simplest(r *ast.ReturnStmt, selects func(ast.Expr) bool) (edit, bool) {
	for i, xs := range t.operands(r) {
		k := slices.IndexFunc(xs, selects)
		if k < 0 {
			continue
		}
		x := xs[k]
		switch {
		case k > 0:
			return edit{t.to(xs[k-1]), t.to(x), ""}, true
		case len(xs) > 1 && t.to(x) <= t.from(xs[1]):
			return edit{t.from(x), t.from(xs[1]), ""}, true
		}
		text := "0"
		if i == 2 {
			text = `""`
		}
		if t.text(x) != text {
			return edit{t.from(x), t.to(x), text}, true
		}
	}
	return edit{}, false
}

// operands returns what each result of a return statement adds up.
func (t *tree) operands(r *ast.ReturnStmt) [][]ast.Expr {
	var out [][]ast.Expr
	for _, x := range r.Results {
		var parts []ast.Expr
		for {
			b, ok := x.(*ast.BinaryExpr)
			if !ok || b.Op != token.ADD {
				break
			}
			parts = append(parts, b.Y)
			x = b.X
		}
		parts = append(parts, x)
		slices.Reverse(parts)
		out = append(out, parts)
	}
	return out
}

// part is something that a change can take out of a function: a statement, or
// what one operand adds to a return statement.
type part struct {
	node ast.Node
	edit edit
}

func (t *tree) parts() []part {
	var out []part
	for _, s := range t.statements() {
		if e, ok := t.remove(s); ok {
			out = append(out, part{s, e})
		}
	}
	if r, ok := t.last().(*ast.ReturnStmt); ok {
		for _, xs := range t.operands(r) {
			for _, x := range xs {
				if e, ok := t.simplest(r, func(y ast.Expr) bool { return x == y }); ok {
					out = append(out, part{x, e})
				}
			}
		}
	}
	return out
}

func (t *tree) line(n ast.Node) int { return strings.Count(t.src[:t.from(n)], "\n") + 2 }

// mentions reports whether a part uses one of some names, outside of the
// statements in its blocks.
func (p part) mentions(names []string) bool {
	found := false
	ast.Inspect(p.node, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok && slices.Contains(names, id.Name) {
			found = true
		}
		_, block := n.(*ast.BlockStmt)
		return !found && !block
	})
	return found
}

// declared lists the variables that a part declares for what follows it.
func (p part) declared() []string {
	var out []string
	switch s := p.node.(type) {
	case *ast.AssignStmt:
		if s.Tok == token.DEFINE {
			for _, x := range s.Lhs {
				out = append(out, x.(*ast.Ident).Name)
			}
		}
	case *ast.DeclStmt:
		if d, ok := s.Decl.(*ast.GenDecl); ok {
			for _, s := range d.Specs {
				if s, ok := s.(*ast.ValueSpec); ok {
					out = append(out, s.Names[0].Name)
				}
			}
		}
	}
	return out
}
