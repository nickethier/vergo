package main

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"os"
	"os/exec"
	"strings"
)

var fs = token.NewFileSet()
var info = types.Info{Defs: map[*ast.Ident]types.Object{}, Uses: map[*ast.Ident]types.Object{}, Types: map[ast.Expr]types.TypeAndValue{}}

type clause struct {
	e          ast.Expr
	text, kind string
}
type function struct {
	name       string
	params     []string
	types      map[string]types.Type
	resultType types.Type
	result     string
	pre, post  []clause
	body       []ast.Stmt
	status     int
}

var funcs = map[string]*function{}

func stop(a ...any) { fmt.Fprintln(os.Stderr, a...); os.Exit(1) }
func check(err error) {
	if err != nil {
		stop(err)
	}
}
func fail(n ast.Node, s string) { stop(fs.Position(n.Pos()), "blocked:", s) }

type env map[string]string
type proof struct {
	fn         *function
	vars       []string
	arrays     []string
	labels     map[string]string
	facts      []string
	abstract   bool
	initial, m env
	edge       string
}

func (p *proof) fresh() string {
	v := fmt.Sprint("v", len(p.vars))
	p.vars = append(p.vars, v)
	return v
}
func (p *proof) query(extra string) string {
	var b strings.Builder
	b.WriteString("(set-logic QF_AUFBV)\n(set-option :timeout 3000)\n")
	for _, v := range p.vars {
		fmt.Fprintf(&b, "(declare-const %s (_ BitVec 64))\n", v)
	}
	for _, a := range p.arrays {
		fmt.Fprintf(&b, "(declare-const %s (Array (_ BitVec 64) (_ BitVec 64)))\n", a)
	}
	for _, f := range p.facts {
		fmt.Fprintf(&b, "(assert %s)\n", f)
	}
	b.WriteString(extra + "\n(check-sat)\n")
	run := func() string {
		cmd := exec.Command("z3", "-in")
		cmd.Stdin = strings.NewReader(b.String())
		o, err := cmd.CombinedOutput()
		if err != nil {
			stop(err, string(o))
		}
		return strings.TrimSpace(string(o))
	}
	s := run()
	if s == "sat" && extra != "" && !p.abstract && len(p.vars) > 0 {
		b.WriteString("(get-value (" + strings.Join(p.vars, " ") + "))\n")
		s = run()
		for v, n := range p.labels {
			s = strings.ReplaceAll(s, "("+v+" ", "("+n+" ")
		}
	}
	return s
}

var sourcePositions = map[ast.Node]token.Position{}

func position(n ast.Node) token.Position {
	if pos, ok := sourcePositions[n]; ok {
		return pos
	}
	return fs.Position(n.Pos())
}
func (p *proof) prove(at ast.Node, goal, msg string) {
	s := p.query("(assert (not " + goal + "))")
	if s == "unsat" {
		fmt.Println(position(at), "proved", msg)
		return
	}
	if strings.HasPrefix(s, "sat") && !p.abstract {
		stop(position(at), "violation:", msg, "\ninput model", strings.TrimPrefix(s, "sat"))
	}
	stop(position(at), "unproved:", msg, "(insufficient guarantees or solver limit)")
}

var ops = map[string]string{"/": "bvudiv", "%": "bvurem", "|": "bvor", "&": "bvand", "^": "bvxor", "<<": "bvshl", ">>": "bvlshr", "+": "bvadd", "-": "bvsub", "*": "bvmul", "<": "bvult", ">": "bvugt", "<=": "bvule", ">=": "bvuge", "==": "=", "!=": "distinct", "&&": "and", "||": "or"}

func (p *proof) expr(e ast.Expr, m env, spec bool) string {
	if v, ok := literal(e); ok {
		return v
	}
	switch x := e.(type) {
	case *ast.IndexExpr:
		s := p.descriptor(x.X, m, spec)
		i := p.expr(x.Index, m, spec)
		p.prove(x, "(bvult "+i+" "+s.length+")", "index bounds")
		return s.load(i, info.TypeOf(x))
	case *ast.SliceExpr:
		return p.reslice(x, m, spec)
	case *ast.ParenExpr:
		return p.expr(x.X, m, spec)
	case *ast.Ident:
		if v, ok := m[x.Name]; ok {
			return v
		}
	case *ast.UnaryExpr:
		if x.Op == token.NOT {
			return "(not " + p.expr(x.X, m, spec) + ")"
		}
	case *ast.BinaryExpr:
		op := ops[x.Op.String()]
		if op == "" || info.Types[x].Value != nil {
			fail(e, "unsupported operator or constant-only expression")
		}
		a := p.expr(x.X, m, spec)
		n := len(p.facts)
		if op == "and" {
			p.facts = append(p.facts, a)
		}
		if op == "or" {
			p.facts = append(p.facts, "(not "+a+")")
		}
		b := p.expr(x.Y, m, spec)
		if op == "and" || op == "or" {
			guard := a
			if op == "or" {
				guard = "(not " + a + ")"
			}
			for i := n + 1; i < len(p.facts); i++ {
				p.facts[i] = "(=> " + guard + " " + p.facts[i] + ")"
			}
			p.facts[n] = "true"
		}
		return p.operation(x, a, b, op)
	case *ast.CallExpr:
		if v, ok := p.builtin(x, m, spec); ok {
			return v
		}
		id, ok := x.Fun.(*ast.Ident)
		if spec || !ok || funcs[id.Name] == nil {
			fail(e, "only direct calls in executable code")
		}
		f := funcs[id.Name]
		verify(f)
		args := env{}
		for i, arg := range x.Args {
			args[f.params[i]] = p.expr(arg, m, false)
		}
		for _, c := range f.pre {
			p.prove(e, p.expr(c.e, args, true), p.fn.name+" -> "+f.name+" "+c.text+" at "+position(c.e).String())
		}
		if !numeric(f.resultType) {
			fail(e, "only numeric direct-call results")
		}
		v := narrow(f.resultType, p.fresh())
		p.abstract = true
		if f.result != "" {
			args[f.result] = v
		}
		for _, c := range f.post {
			p.facts = append(p.facts, p.expr(c.e, args, true))
		}
		return v
	}
	fail(e, "unsupported expression or unavailable binding")
	return ""
}
func verify(f *function) {
	if f.status == 2 {
		return
	}
	if f.status == 1 {
		stop("blocked: recursion", f.name)
	}
	f.status = 1
	p := proof{fn: f, labels: map[string]string{}}
	m := env{}
	for _, n := range f.params {
		m[n] = p.input(n, f.types[n])
	}
	for _, c := range f.pre {
		goal := p.expr(c.e, m, true)
		p.facts = append(p.facts, goal)
	}
	if len(f.pre) > 0 {
		switch p.query("") {
		case "unsat":
			stop("empty domain:", f.name)
		case "sat":
		default:
			stop("unproved domain:", f.name)
		}
	}
	p.initial = maps.Clone(m)
	p.m = m
	for _, q := range run([]*proof{&p}, f.body) {
		if q.edge != "return" && q.edge != "panic" {
			stop("missing return")
		}
	}
	f.status = 2
}
func main() {
	if len(os.Args) > 2 && os.Args[1] == "tool" {
		tool(os.Args[2:])
		return
	}
	strict := len(os.Args) == 4 && os.Args[1] == "-check"
	if strict {
		os.Args = os.Args[1:]
	}
	if len(os.Args) != 3 {
		stop("usage: contractgo [-check] input.goc output.o")
	}
	path := os.Args[1]
	if path == "migrate" {
		path = os.Args[2]
	}
	data, err := os.ReadFile(path)
	check(err)
	if os.Args[1] == "migrate" {
		migrate(data)
		return
	}
	if !strict && !hasAt(data) {
		cmd := exec.Command("go", "tool", "compile", "-o", os.Args[2], os.Args[1])
		cmd.Stdout = os.Stdout
		cmd.Stderr = os.Stderr
		check(cmd.Run())
		return
	}
	arch, err := exec.Command("go", "env", "GOARCH").Output()
	check(err)
	sz := types.SizesFor("gc", strings.TrimSpace(string(arch)))
	if sz == nil || sz.Sizeof(types.Typ[types.Int]) != 8 {
		stop("requires 64-bit int")
	}
	for _, f := range read(os.Args[1], data) {
		verify(f)
	}
	eraseRangeBindings(erased)
	dir, err := os.MkdirTemp("", "contractgo")
	check(err)
	file := dir + "/plain.go"
	check(os.WriteFile(file, erased, 0600))
	cmd := exec.Command("go", "tool", "compile", "-o", os.Args[2], file)
	out, err := cmd.CombinedOutput()
	os.RemoveAll(dir)
	if err != nil {
		stop(err, string(out))
	}
	fmt.Println("compiled", os.Args[2])
}
