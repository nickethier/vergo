package main

import (
	"cmp"
	"fmt"
	"go/ast"
	"go/format"
	"go/token"
	"go/types"
	"maps"
	"regexp"
	"slices"
	"strings"
)

// finding is a generated function with a wrong model.
type finding struct {
	seed            uint64
	src             string
	platform, route string
	by              string
	inputs          [][]string // for which the model is wrong
	example         mismatch
	function        *function

	tried map[string]bool
	tree  *tree
	queue [][]edit // changes of the tree that are not tried yet
	next  string   // several changes that each kept the difference
}

const shrinkTries = 16 // variants of each finding in one package

// differences returns one finding for each function with a wrong model.
func differences(ms []*model) map[string]*finding {
	out := map[string]*finding{}
	for _, m := range ms {
		if len(m.wrong) == 0 || out[m.function.Name] != nil {
			continue
		}
		first := m.wrong[0]
		f := &finding{platform: m.platform, route: m.route, by: first.by, example: first, function: m.function}
		for _, w := range m.wrong {
			if w.by == f.by && len(f.inputs) < 3 {
				f.inputs = append(f.inputs, m.function.Inputs[w.call.C])
			}
		}
		out[m.function.Name] = f
	}
	return out
}

// shrink makes the functions of findings smaller as long as the same model
// stays wrong for the same inputs.
func (h hunt) shrink(c *checker, fs []*finding) error {
	groups := map[string][]*finding{}
	for _, f := range fs {
		f.tried = map[string]bool{}
		if err := f.open(c, f.src); err != nil {
			return err
		}
		key := f.platform + " " + f.route + " " + f.by
		groups[key] = append(groups[key], f)
	}
	for _, group := range groups {
		for len(group) != 0 {
			var err error
			if group, err = h.shrinkStep(c, distinct(group)); err != nil {
				return err
			}
		}
	}
	return nil
}

// distinct drops findings that shrink to the same source as an earlier one.
func distinct(fs []*finding) []*finding {
	seen := map[string]bool{}
	return slices.DeleteFunc(fs, func(f *finding) bool {
		k := f.shape()
		if seen[k] {
			f.queue = nil
			return true
		}
		seen[k] = true
		return false
	})
}

// open makes src the current source.
func (f *finding) open(c *checker, src string) error {
	t, err := c.tree(src)
	if err != nil {
		return err
	}
	f.src, f.tree, f.queue = src, t, t.changes()
	return nil
}

// shrinkStep tries a few changes of each finding and returns the findings that
// may still become smaller.
func (h hunt) shrinkStep(c *checker, fs []*finding) ([]*finding, error) {
	var srcs []string
	type try struct {
		f     *finding
		edits []edit
	}
	var tries []try
	for _, f := range fs {
		add := func(src string, edits []edit) bool {
			if src == "" || cost(src) >= cost(f.src) || f.tried[src] {
				return false
			}
			f.tried[src] = true
			srcs, tries = append(srcs, src), append(tries, try{f, edits})
			return true
		}
		n := 0
		if add(f.next, nil) {
			n++
		}
		f.next = ""
		for n < shrinkTries && len(f.queue) != 0 {
			if add(f.tree.apply(slices.Clone(f.queue[0])...), f.queue[0]) {
				n++
			}
			f.queue = f.queue[1:]
		}
	}
	srcs, err := c.settle(srcs)
	if err != nil {
		return nil, err
	}
	full, at := compact(srcs)
	if len(full) != 0 {
		inputs := map[string][][]string{}
		for k := range full {
			inputs[fmt.Sprintf("F%d", k)] = tries[at[k]].f.inputs
		}
		first := fs[0]
		cfg := comparison{routes: []string{first.route}, inputs: inputs}
		if first.by == "lean" {
			cfg.leanOneOf = 1
		}
		ms, err := h.compareSources(full, first.platform, cfg)
		if err != nil {
			return nil, err
		}
		kept := map[*finding][]int{}
		found := differences(ms)
		for k := range full {
			if d := found[fmt.Sprintf("F%d", k)]; d != nil && d.by == first.by {
				kept[tries[at[k]].f] = append(kept[tries[at[k]].f], k)
			}
		}
		for f, ks := range kept {
			if err := f.accept(c, full, ks, found, func(k int) []edit { return tries[at[k]].edits }); err != nil {
				return nil, err
			}
		}
	}
	return slices.DeleteFunc(fs, func(f *finding) bool { return len(f.queue) == 0 && f.next == "" }), nil
}

// accept continues with the smallest of the variants ks.
func (f *finding) accept(c *checker, srcs []string, ks []int, found map[string]*finding, edits func(int) []edit) error {
	best := slices.MinFunc(ks, func(a, b int) int { return cmp.Compare(cost(srcs[a]), cost(srcs[b])) })
	if cost(srcs[best]) >= cost(f.src) {
		return nil
	}
	var all []edit
	for _, k := range ks {
		all = append(all, edits(k)...)
	}
	next := ""
	if len(ks) > 1 {
		next = f.tree.apply(all...)
	}
	f.example = found[fmt.Sprintf("F%d", best)].example
	f.next = next
	return f.open(c, rename(srcs[best], nameOf(f.src)))
}

// changes lists edits that make a function smaller, the largest first.
func (t *tree) changes() [][]edit {
	var out [][]edit
	parts := t.parts()
	for n := len(parts) / 2; n > 1; n /= 2 {
		for i := 0; i+n <= len(parts); i += n {
			var some []edit
			for _, p := range parts[i : i+n] {
				some = append(some, p.edit)
			}
			out = append(out, some)
		}
	}
	single := func(e edit) { out = append(out, []edit{e}) }
	for _, p := range parts {
		single(p.edit)
	}
	for _, s := range t.statements() {
		for _, e := range t.unwrap(s) {
			single(e)
		}
		for _, e := range t.callsAlone(s) {
			single(e)
		}
	}
	chunks := out
	out = nil
	t.expressions(single)
	slices.SortStableFunc(out, func(a, b []edit) int { return cmp.Compare(gain(b[0]), gain(a[0])) })
	return append(chunks, out...)
}

// cost is what shrinking makes smaller. A name counts for more than a constant.
func cost(src string) int { return len(src) + 2*len(letters.FindAllString(src, -1)) }

var letters = regexp.MustCompile(`[A-Za-z]\w*`)

func gain(e edit) int { return e.to - e.from - len(e.text) }

// unwrap replaces a statement by the statements of one of its blocks.
func (t *tree) unwrap(s ast.Stmt) []edit {
	var out []edit
	add := func(list []ast.Stmt) {
		if len(list) != 0 {
			out = append(out, edit{t.from(s), t.lineEnd(s), t.src[t.from(list[0]):t.lineEnd(list[len(list)-1])] + "\n"})
		}
	}
	inner := s
	if l, ok := s.(*ast.LabeledStmt); ok {
		inner = l.Stmt
	}
	var body *ast.BlockStmt
	switch n := inner.(type) {
	case *ast.IfStmt:
		body = n.Body
		if b, ok := n.Else.(*ast.BlockStmt); ok {
			add(b.List)
			out = append(out, edit{t.to(n.Body), t.to(n), ""})
		}
	case *ast.ForStmt:
		body = n.Body
	case *ast.RangeStmt:
		body = n.Body
	case *ast.SwitchStmt:
		body = n.Body
	case *ast.TypeSwitchStmt:
		body = n.Body
	}
	if body == nil {
		return out
	}
	if len(body.List) != 0 {
		if _, ok := body.List[0].(*ast.CaseClause); ok {
			for _, c := range body.List {
				add(c.(*ast.CaseClause).Body)
				out = append(out, edit{t.from(c), t.to(c), ""})
			}
			return out
		}
	}
	add(body.List)
	return out
}

// callsAlone replaces a statement by one of the calls in it or in its condition.
func (t *tree) callsAlone(s ast.Stmt) []edit {
	var xs []ast.Expr
	switch s := s.(type) {
	case *ast.AssignStmt:
		xs = s.Rhs
	case *ast.ExprStmt:
		xs = append(xs, s.X)
	case *ast.IfStmt:
		xs = append(xs, s.Cond)
	}
	var out []edit
	for _, x := range xs {
		ast.Inspect(x, func(n ast.Node) bool {
			if c, ok := n.(*ast.CallExpr); ok && t.info.TypeOf(c) != nil {
				if _, several := t.info.TypeOf(c).(*types.Tuple); !several && !t.info.Types[c.Fun].IsType() {
					out = append(out, edit{t.from(s), t.to(s), "_ = " + t.text(c)})
				}
			}
			_, inside := n.(*ast.FuncLit)
			return !inside
		})
	}
	return out
}

// expressions replaces expressions by a part of the same type or by a constant.
// It leaves alone what bounds a loop, the size of a value or a slice within its
// length, and the order that a sort needs.
func (t *tree) expressions(add func(edit)) {
	ast.Inspect(t.f.Body, func(n ast.Node) bool { return t.expression(n, add) })
}

func isInteger(x types.Type) bool {
	b, ok := x.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsInteger != 0
}

// expression adds the replacements of one expression and reports whether to
// look at its parts.
func (t *tree) expression(n ast.Node, add func(edit)) bool {
	visit := func(n ast.Node) {
		ast.Inspect(n, func(m ast.Node) bool { return t.expression(m, add) })
	}
	switch n := n.(type) {
	case *ast.ForStmt:
		visit(n.Body)
		return false
	case *ast.RangeStmt:
		if !isInteger(t.info.TypeOf(n.X)) {
			visit(n.X)
		}
		visit(n.Body)
		return false
	case *ast.AssignStmt:
		for _, x := range n.Rhs {
			visit(x)
		}
		for _, x := range n.Lhs {
			if x, ok := x.(*ast.IndexExpr); ok {
				visit(x.Index)
			}
		}
		return false
	case *ast.CallExpr:
		text := t.text(n.Fun)
		t.replace(n, add)
		if strings.HasPrefix(text, "sort.") || strings.HasPrefix(text, "slices.Sort") || text == "strings.Repeat" || text == "make" {
			return false
		}
		return true
	case *ast.SliceExpr:
		t.replace(n, add)
		return n.High == nil
	case *ast.BinaryExpr:
		t.replace(n, add)
		return true
	case ast.Expr:
		t.replace(n, add)
	}
	return true
}

// localName writes a type as the functions of the package do.
func localName(t types.Type) string {
	return types.TypeString(t, func(p *types.Package) string {
		if p.Path() == "x" {
			return ""
		}
		return p.Name()
	})
}

func (t *tree) replace(x ast.Expr, add func(edit)) {
	tv, ok := t.info.Types[x]
	if !ok || !tv.IsValue() {
		return
	}
	before := cost(t.text(x))
	try := func(text string) {
		if cost(text) < before {
			add(edit{t.from(x), t.to(x), text})
		}
	}
	if b, ok := tv.Type.Underlying().(*types.Basic); ok {
		var constants []string
		switch {
		case b.Info()&types.IsInteger != 0:
			constants = []string{"1", "0"}
		case b.Info()&types.IsString != 0:
			constants = []string{`"a"`, `""`}
		case b.Info()&types.IsBoolean != 0:
			constants = []string{"true"}
		}
		for _, c := range constants {
			if tv.Type != types.Typ[b.Kind()] && b.Info()&types.IsUntyped == 0 || b.Kind() != types.Int && b.Info()&types.IsInteger != 0 {
				c = localName(tv.Type) + "(" + c + ")"
			}
			try(c)
		}
	}
	// A mask bounds what it stands for.
	if b, ok := x.(*ast.BinaryExpr); ok && (b.Op == token.AND || b.Op == token.REM) {
		return
	}
	ast.Inspect(x, func(n ast.Node) bool {
		y, ok := n.(ast.Expr)
		if ok && y != x {
			if tw, ok := t.info.Types[y]; ok && tw.IsValue() && types.Identical(tv.Type, tw.Type) {
				try(t.text(y))
			}
		}
		_, inside := n.(*ast.FuncLit)
		return !inside || n == ast.Node(x)
	})
}

var (
	generated = regexp.MustCompile(`\b(` + strings.Join(slices.Sorted(maps.Values(prefixes)), "|") + `|v)\d+\b`)
	digits    = regexp.MustCompile(`\b\d+\b`)
	converted = regexp.MustCompile(`\bu?int\d*\(1\)`)
	parameter = regexp.MustCompile(`\b[xy]\b`)
	comment   = regexp.MustCompile(`(?m) *//[a-z0-9,]*$`)
)

// shape is the source without the names and numbers that a generator chose.
func (f *finding) shape() string {
	names := map[string]string{}
	src := digits.ReplaceAllString(rename(plainSource(f.src), "F"), "1")
	src = parameter.ReplaceAllString(converted.ReplaceAllString(src, "1"), "x")
	// It does not matter which result shows the difference.
	if body, last, ok := strings.Cut(src, "\n\treturn "); ok {
		results := strings.Split(strings.TrimSuffix(last, "\n}\n"), ",\n\t\t")
		results = slices.DeleteFunc(results, func(r string) bool { return r == "1" || r == "x" || r == "s" || r == `""` })
		slices.Sort(results)
		src = body + "\n\treturn " + strings.Join(results, ", ")
	}
	return generated.ReplaceAllStringFunc(src, func(s string) string {
		if names[s] == "" {
			names[s] = fmt.Sprintf("v%d", len(names))
		}
		return names[s]
	})
}

// plainSource drops the comments with the families.
func plainSource(src string) string {
	out, err := format.Source([]byte(comment.ReplaceAllString(src, "")))
	if err != nil {
		return src
	}
	return string(out)
}
