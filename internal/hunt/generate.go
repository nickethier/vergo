package main

import (
	_ "embed"
	"fmt"
	"go/ast"
	"go/format"
	"go/parser"
	"math/rand/v2"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

//go:embed prelude.go.tmpl
var prelude string

//go:embed grammar.txt
var grammarText string

// grammar holds the rules of grammar.txt.
type grammar struct {
	families   []string            // without base
	statements map[string][]string // by family
	exprs      map[string][]rule   // by type
	observers  map[string][]string // by type
}

type rule struct{ family, text string }

var rules = readGrammar(grammarText)

func readGrammar(text string) grammar {
	g := grammar{statements: map[string][]string{}, exprs: map[string][]rule{}, observers: map[string][]string{}}
	family := ""
	for line := range strings.Lines(text) {
		line = strings.TrimSpace(line)
		if line == "" || strings.HasPrefix(line, "#") {
			continue
		}
		if name, ok := strings.CutPrefix(line, "== "); ok {
			family = name
			if family != "base" {
				g.families = append(g.families, family)
			}
		} else if kind, expr, ok := strings.Cut(line, " => "); ok {
			g.exprs[kind] = append(g.exprs[kind], rule{family, expr})
		} else if kind, expr, ok := strings.Cut(line, " -> "); ok {
			g.observers[kind] = append(g.observers[kind], expr)
		} else {
			g.statements[family] = append(g.statements[family], line)
		}
	}
	return g
}

type variable struct {
	name, kind string
	fixed      bool // a loop counter, which nothing may write
}

// generator writes one function.
type generator struct {
	r        *rand.Rand
	families []string // that this function combines
	vars     []variable
	count    int             // of the names so far
	used     map[string]bool // the families in the current statement
	before   []string        // declarations that the current statement needs
	outer    int             // variables that such a declaration may use
	blocks   int             // around the current statement
	loops    int             // around the current statement
	closures int             // around the current expression
	header   bool            // whether a literal with braces needs parentheses
}

const signature = "(x, y int, s string, xs []int) (int, int, string)"

// generate returns the source of a random function.
func generate(r *rand.Rand, name string) string {
	g := &generator{r: r, vars: []variable{{"x", "int", false}, {"y", "int", false}, {"s", "string", false}, {"xs", "[]int", false}}}
	for _, i := range r.Perm(len(rules.families))[:2+r.IntN(3)] {
		g.families = append(g.families, rules.families[i])
	}
	sig := signature
	if slices.Contains(g.families, "outside") || slices.Contains(g.families, "clients") {
		sig = strings.Replace(sig, ")", ", o source)", 1)
		g.vars = append(g.vars, variable{"o", "source", false})
	}
	if slices.Contains(g.families, "outlets") {
		sig = strings.Replace(sig, ")", ", k outlet, ctx context.Context)", 1)
		g.vars = append(g.vars, variable{"k", "outlet", false}, variable{"ctx", "ctx", true})
	}
	body := g.statements(4 + r.IntN(7))
	src := "func " + name + sig + " {\n" + body + g.results() + "}\n"
	out, err := format.Source([]byte(src))
	if err != nil {
		panic(fmt.Sprintf("generated function does not parse: %v\n%s", err, src))
	}
	return string(out)
}

func (g *generator) statements(n int) string {
	var b strings.Builder
	for range n {
		b.WriteString(g.statement())
	}
	return b.String()
}

// statement tries rules until one fits the variables.
func (g *generator) statement() string {
	outer := *g
	for range 50 {
		family := pick(g.r, g.families)
		if g.r.IntN(6) == 0 {
			family = "base"
		}
		text := pick(g.r, rules.statements[family])
		if g.blocks >= 2 && strings.Contains(text, "...") {
			continue
		}
		g.used, g.before, g.outer = map[string]bool{family: true}, nil, len(g.vars)
		g.header = strings.Contains(text, "{ ...") || strings.HasPrefix(text, "for") || strings.HasPrefix(text, "if") || strings.HasPrefix(text, "switch")
		text, kept, ok := g.expand(text, 2)
		if ok {
			text += " //" + strings.Join(familiesOf(g.used), ",") + "\n"
			text = strings.Join(g.before, "") + text
			_, err := parser.ParseFile(newFiles(), "", "package p; func _() {\nfor {\n"+text+"}\n}", parser.SkipObjectResolution)
			ok = err == nil
		}
		vars, count := append(slices.Clone(outer.vars), kept...), g.count
		*g = outer
		g.count = count
		if ok {
			g.vars = vars
			return text
		}
	}
	return ""
}

func familiesOf(used map[string]bool) []string {
	var out []string
	for _, f := range rules.families {
		if used[f] {
			out = append(out, f)
		}
	}
	return out
}

var (
	hole = regexp.MustCompile(`<([-+#&~]?)([\w\[\]*(). ]+)>|\.\.\.( }|;)| \{|func\(`)

	// growing lists the types whose values a loop could double in each pass.
	growing = []string{"string", "[]string", "[]byte", "error", "op", "func() int", "[]op"}
)

// expand fills the holes of a rule. It also returns the variables that
// the statements after this one can use.
func (g *generator) expand(text string, depth int) (out string, kept []variable, ok bool) {
	visible, closures, loops := len(g.vars), g.closures, g.loops
	defer func() { g.vars, g.closures, g.loops = g.vars[:visible], closures, loops }()
	g.vars = slices.Clone(g.vars)
	var names []string
	var inner []variable
	var b strings.Builder
	if strings.HasPrefix(text, "for ") || strings.Contains(text, ": for ") {
		g.loops++
	}
	at := 0
	for _, m := range hole.FindAllStringSubmatchIndex(text, -1) {
		b.WriteString(text[at:m[0]])
		at = m[1]
		token := text[m[0]:m[1]]
		switch {
		case token == " {": // of a block, not of a literal
			b.WriteString(token)
			g.vars = append(g.vars, inner...)
			inner = nil
			continue
		case token == "func(":
			b.WriteString(token)
			g.closures++
			continue
		case strings.HasPrefix(token, "..."):
			b.WriteString("\n" + g.block() + token[3:])
			continue
		}
		mark, kind := text[m[2]:m[3]], text[m[4]:m[5]]
		if n, err := strconv.Atoi(kind); err == nil {
			b.WriteString(names[n-1])
			continue
		}
		switch mark {
		case "":
			b.WriteString(g.expr(kind, depth))
		case "&", "~":
			name, ok := g.target(kind, mark == "~")
			if !ok {
				return "", nil, false
			}
			if v := g.before; len(v) != 0 && strings.HasPrefix(v[len(v)-1], name+" := ") {
				kept = append(kept, variable{name, kind, false})
			}
			b.WriteString(name)
			names = append(names, name)
		default:
			v := variable{g.name(kind), kind, mark == "#"}
			b.WriteString(v.name)
			names = append(names, v.name)
			if mark == "+" {
				kept = append(kept, v)
			} else {
				inner = append(inner, v)
			}
		}
	}
	b.WriteString(text[at:])
	return b.String(), kept, true
}

// block returns nested statements.
func (g *generator) block() string {
	outer := *g
	g.blocks++
	text := g.statements(1 + g.r.IntN(3))
	// Outside, nothing could see the variables of the block.
	for _, v := range g.vars[len(outer.vars):] {
		if as := rules.observers[v.kind]; len(as) != 0 && g.r.IntN(3) != 0 {
			if a := pick(g.r, as); !isText(v.kind, a) {
				text += pick(g.r, []string{"x", "y"}) + " += " + strings.ReplaceAll(a, "@", v.name) + "\n"
			}
		}
	}
	count := g.count
	*g = outer
	g.count = count
	return text
}

var prefixes = map[string]string{"int": "n", "string": "t", "bool": "ok", "[]int": "ys", "error": "err", "label": "L", "op": "f", "func() int": "f", "point": "p", "*point": "q", "*int": "q", "[]point": "ps", "box": "b", "map[string]int": "m", "map[int]int": "m", "any": "e", "shape": "e", "source": "o", "outlet": "k", "ctx": "ctx"}

func (g *generator) name(kind string) string {
	g.count++
	prefix := prefixes[kind]
	if prefix == "" {
		prefix = "v"
	}
	return prefix + strconv.Itoa(g.count)
}

// pick chooses a variable, more often a recent one.
func (g *generator) pick(kind string, write bool) (string, bool) {
	var names []string
	for _, v := range g.vars {
		if v.kind == kind && !(write && v.fixed) {
			names = append(names, v.name)
		}
	}
	// A function that calls a variable could come to call itself.
	if len(names) == 0 || g.closures != 0 && (kind == "op" || kind == "func() int" || kind == "[]op") {
		return "", false
	}
	return names[max(g.r.IntN(len(names)), g.r.IntN(len(names)))], true
}

// target returns a variable that a rule writes, and declares one if needed.
func (g *generator) target(kind string, always bool) (string, bool) {
	if g.loops != 0 && !always && slices.Contains(growing, kind) {
		return "", false
	}
	if name, ok := g.pick(kind, true); ok {
		return name, true
	}
	if len(rules.exprs[kind]) == 0 || g.closures != 0 {
		return "", false
	}
	// The declaration stands before the statement and cannot use its variables.
	all, header := g.vars, g.header
	g.vars, g.header = g.vars[:g.outer], false
	value := g.expr(kind, 1)
	g.vars, g.header = all, header
	name := g.name(kind)
	g.before = append(g.before, name+" := "+value+"\n")
	return name, true
}

// expr returns an expression of a type.
func (g *generator) expr(kind string, depth int) string {
	if g.r.IntN(5) < 3 || depth <= 0 {
		if name, ok := g.pick(kind, false); ok {
			return name
		}
	}
	var fit []rule
	for _, r := range rules.exprs[kind] {
		if r.family == "base" || slices.Contains(g.families, r.family) {
			fit = append(fit, r)
		}
	}
	if len(fit) == 0 {
		fit = rules.exprs[kind][:1]
	}
	for range 10 {
		r := pick(g.r, fit)
		if own := g.own(fit); len(own) != 0 && g.r.IntN(2) == 0 {
			r = pick(g.r, own)
		}
		if depth <= 0 {
			r = fit[0]
		}
		before := g.before
		text, kept, ok := g.expand(r.text, depth-1)
		if !ok || len(kept) != 0 {
			g.before = before
			continue
		}
		g.used[r.family] = true
		return g.wrap(text)
	}
	text, _, _ := g.expand(fit[0].text, 0)
	return g.wrap(text)
}

func (g *generator) own(rs []rule) []rule {
	return slices.DeleteFunc(slices.Clone(rs), func(r rule) bool { return r.family == "base" })
}

// wrap adds parentheses if an operand needs them.
func (g *generator) wrap(text string) string {
	e, err := parser.ParseExpr(text)
	if err != nil {
		return text
	}
	switch e.(type) {
	case *ast.BinaryExpr, *ast.UnaryExpr, *ast.StarExpr, *ast.FuncLit:
		return "(" + text + ")"
	}
	if g.header && strings.Contains(text, "{") {
		return "(" + text + ")"
	}
	return text
}

// results returns a return statement that observes variables, one on each line.
func (g *generator) results() string {
	g.used = map[string]bool{}
	sums := [][]string{nil, nil, nil}
	vars := slices.Clone(g.vars)
	g.r.Shuffle(len(vars), func(i, j int) { vars[i], vars[j] = vars[j], vars[i] })
	for _, v := range vars[:min(7, len(vars))] {
		if len(rules.observers[v.kind]) == 0 {
			continue
		}
		text := strings.ReplaceAll(pick(g.r, rules.observers[v.kind]), "@", v.name)
		i := g.r.IntN(2)
		if isText(v.kind, text) {
			i = 2
		}
		sums[i] = append(sums[i], text)
	}
	if g.r.IntN(2) == 0 {
		g.before = nil
		if text := g.expr("int", 1); len(g.before) == 0 {
			sums[0] = append(sums[0], text)
		}
	}
	for i, simplest := range []string{"0", "0", `""`} {
		if len(sums[i]) == 0 {
			sums[i] = []string{simplest}
		}
	}
	return "return " + strings.Join(sums[0], " +\n") + ",\n" + strings.Join(sums[1], " +\n") + ",\n" + strings.Join(sums[2], " +\n") + "\n"
}

// isText reports whether an observer returns a string.
func isText(kind, text string) bool {
	return kind == "string" || strings.HasPrefix(text, "string(") || strings.HasPrefix(text, "strings.Join(") || strings.HasSuffix(text, ".String()")
}
