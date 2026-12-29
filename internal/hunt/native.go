package main

import (
	"bufio"
	"bytes"
	_ "embed"
	"encoding/json"
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"math/rand/v2"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"time"

	"github.com/nickethier/vergo/internal/core"
	"golang.org/x/tools/go/packages"
)

// function is a Go function to compare with its models.
type function struct {
	Name    string
	Params  []types.Type
	Results []types.Type
	// Texts and Words are constants that appear in it, as Go source.
	Texts, Words []string
	Inputs       [][]string // the arguments of each call, as Go source
}

// call is what one call of a compiled function did.
type call struct {
	F, C      int
	Args, Out []core.Value
	Panic     string
	// Answers has what each method of an interface returns, in parts.
	Answers map[string][]answerPart
}

//go:embed native.go.tmpl
var nativeDriver string

const (
	driverFile = "zz_hunt_test.go"
	rulesFile  = "zz_rules_test.go"
)

// functions lists the exported functions of a package whose inputs and results
// the comparison can write down.
func functions(dir string) (string, []function, error) {
	cfg := packages.Config{Dir: dir, Mode: packages.NeedName | packages.NeedTypes | packages.NeedSyntax | packages.NeedTypesInfo | packages.NeedImports | packages.NeedDeps, Env: os.Environ()}
	ps, err := packages.Load(&cfg, ".")
	if err != nil {
		return "", nil, err
	}
	if len(ps) != 1 || len(ps[0].Errors) != 0 {
		return "", nil, fmt.Errorf("load %s: %v", dir, ps[0].Errors)
	}
	scope := ps[0].Types.Scope()
	var out []function
	for _, name := range scope.Names() {
		f, ok := scope.Lookup(name).(*types.Func)
		if !ok || !f.Exported() {
			continue
		}
		sig := f.Signature()
		if sig.TypeParams().Len() != 0 || sig.Variadic() || sig.Results().Len() == 0 {
			continue
		}
		fn := function{Name: name}
		for v := range sig.Params().Variables() {
			fn.Params = append(fn.Params, v.Type())
		}
		for v := range sig.Results().Variables() {
			fn.Results = append(fn.Results, v.Type())
		}
		for _, file := range ps[0].Syntax {
			for _, d := range file.Decls {
				if d, ok := d.(*ast.FuncDecl); ok && d.Recv == nil && d.Name.Name == name {
					fn.Texts, fn.Words = constants(d)
				}
			}
		}
		if !slices.ContainsFunc(fn.Params, func(t types.Type) bool { return !givable(t, f.Pkg()) }) && !slices.ContainsFunc(fn.Results, func(t types.Type) bool { return !writable(t, f.Pkg()) }) {
			out = append(out, fn)
		}
	}
	return ps[0].Name, out, nil
}

// constants returns the short texts and numbers in a function.
func constants(f *ast.FuncDecl) (texts, words []string) {
	ast.Inspect(f, func(n ast.Node) bool {
		if l, ok := n.(*ast.BasicLit); ok {
			switch {
			case l.Kind == token.STRING && len(l.Value) < 20:
				texts = append(texts, l.Value)
			case l.Kind == token.INT:
				if v, err := strconv.ParseInt(l.Value, 0, 32); err == nil {
					words = append(words, strconv.FormatInt(v, 10))
				}
			}
		}
		return true
	})
	return texts, words
}

// writable reports whether the package can write every value of a type as a
// literal. It imports no other package for that.
func writable(t types.Type, pkg *types.Package) bool {
	return writableIn(t, pkg, false, nil)
}

// givable reports whether the driver can make arguments of a type.
func givable(t types.Type, pkg *types.Package) bool {
	return writableIn(t, pkg, true, nil) || faked(t) && t.(*types.Named).Obj().Pkg() == pkg || pointer(t) && writableIn(t.(*types.Pointer).Elem(), pkg, true, nil)
}

// pointer reports whether t is a pointer to a declared struct.
func pointer(t types.Type) bool {
	p, ok := t.(*types.Pointer)
	if !ok {
		return false
	}
	_, named := p.Elem().(*types.Named)
	_, structure := p.Elem().Underlying().(*types.Struct)
	return named && structure
}

// writableIn also allows maps if maps is set. The comparison cannot tell the order
// of the entries in a result.
func writableIn(t types.Type, pkg *types.Package, maps bool, in []types.Type) bool {
	if slices.Contains(in, t) {
		return false
	}
	if named, ok := t.(*types.Named); ok && named.Obj().Pkg() != pkg {
		return false
	}
	in = append(in, t)
	switch u := t.Underlying().(type) {
	case *types.Basic:
		return u.Info()&(types.IsInteger|types.IsBoolean|types.IsString|types.IsFloat) != 0
	case *types.Slice:
		return writableIn(u.Elem(), pkg, maps, in)
	case *types.Array:
		return writableIn(u.Elem(), pkg, maps, in)
	case *types.Map:
		_, plain := u.Key().Underlying().(*types.Basic)
		return maps && plain && !hasFloat(u.Key()) && writableIn(u.Key(), pkg, maps, in) && writableIn(u.Elem(), pkg, maps, in)
	case *types.Struct:
		for f := range u.Fields() {
			if f.Name() == "_" || !writableIn(f.Type(), pkg, maps, in) {
				return false
			}
		}
		return true
	}
	return false
}

var (
	texts = []string{`""`, `"a"`, `"ab"`, `"b,a"`, `",a,,b"`, `" x y "`, `"12"`, `"-7"`, `"Ab1é"`, `"\xff\xc3a"`, `"aaaaaa"`, `"é世\U0001F600"`, `"0x1F"`, `"K\u212a"`}
	words = []string{"0", "1", "2", "3", "4", "5", "7", "8", "10", "31", "32", "33", "63", "64", "65", "100", "127", "128", "255", "256", "1237"}
)

// literal writes a random Go value of a type. It often uses a constant of f.
func (f function) literal(t types.Type, r *rand.Rand) string {
	words, texts := words, texts
	if len(f.Words) != 0 && r.IntN(3) == 0 {
		words = f.Words
	}
	if len(f.Texts) != 0 && r.IntN(3) == 0 {
		texts = f.Texts
	}
	name := types.TypeString(t, func(*types.Package) string { return "" })
	switch u := t.Underlying().(type) {
	case *types.Basic:
		switch {
		case u.Info()&types.IsBoolean != 0:
			return convert(name, u, []string{"false", "true"}[r.IntN(2)])
		case u.Info()&types.IsString != 0:
			return convert(name, u, pick(r, texts))
		case u.Info()&types.IsFloat != 0:
			fs := []string{"0", "1", "-1", "0.5", "2.5", "-3.75", "1e10", "16777217", "0.1", "1e300 * 10", "-1e-320"}
			return fmt.Sprintf("%s(huntFloat(%s))", name, pick(r, append(fs, "huntNaN", "huntInf", "-huntInf", "huntZero")))
		case u.Info()&types.IsUnsigned != 0:
			if r.IntN(5) == 0 {
				return fmt.Sprintf("^%s(%d)", name, r.IntN(3))
			}
		default:
			if k := r.IntN(10); k == 0 {
				return fmt.Sprintf("huntLeast[%s]()+%d", name, r.IntN(2))
			} else if k == 1 {
				return fmt.Sprintf("^(huntLeast[%s]()+%d)", name, r.IntN(2))
			} else if k < 5 {
				return fmt.Sprintf("huntCut[%s](-%s)", name, pick(r, words))
			}
		}
		if r.IntN(2) == 0 {
			return fmt.Sprintf("%s(%d)", name, r.IntN(4))
		}
		return fmt.Sprintf("huntCut[%s](%s)", name, pick(r, words))
	case *types.Slice, *types.Array:
		elem, n := types.Type(nil), r.IntN(6)
		if a, ok := u.(*types.Array); ok {
			elem, n = a.Elem(), int(a.Len())
		} else {
			elem = u.(*types.Slice).Elem()
			if n == 0 && r.IntN(2) == 0 {
				return "(" + name + ")(nil)"
			}
		}
		return name + "{" + strings.Join(f.literals(slices.Repeat([]types.Type{elem}, n), r), ", ") + "}"
	case *types.Map:
		n := r.IntN(4)
		if n == 0 && r.IntN(2) == 0 {
			return "(" + name + ")(nil)"
		}
		var keys, entries []string
		for _, k := range f.literals(slices.Repeat([]types.Type{u.Key()}, n), r) {
			if x := f.literal(u.Elem(), r); !slices.Contains(keys, k) {
				keys, entries = append(keys, k), append(entries, k+": "+x)
			}
		}
		return name + "{" + strings.Join(entries, ", ") + "}"
	case *types.Pointer:
		if r.IntN(6) == 0 {
			return "(" + name + ")(nil)"
		}
		return "&" + f.literal(u.Elem(), r)
	case *types.Interface:
		return fmt.Sprintf("huntOutside[%s](%d)", name, r.IntN(1<<16))
	case *types.Struct:
		var ts []types.Type
		for v := range u.Fields() {
			ts = append(ts, v.Type())
		}
		return name + "{" + strings.Join(f.literals(ts, r), ", ") + "}"
	}
	panic("no literal for " + name)
}

// convert writes a constant of a type of the package.
func convert(name string, u *types.Basic, constant string) string {
	if name == u.Name() {
		return constant
	}
	return name + "(" + constant + ")"
}

func (f function) literals(ts []types.Type, r *rand.Rand) []string {
	var out []string
	for _, t := range ts {
		out = append(out, f.literal(t, r))
	}
	return out
}

func pick[T any](r *rand.Rand, xs []T) T { return xs[r.IntN(len(xs))] }

// randomInputs depend only on the seed and on the name and constants of f.
func (f function) randomInputs(n int, seed uint64) [][]string {
	r := rand.New(rand.NewPCG(seed, nameSeed(f.Name)))
	if len(f.Params) == 0 {
		n = 1
	}
	var out [][]string
	for range n {
		out = append(out, f.literals(f.Params, r))
	}
	return out
}

// writeDriver adds a test to the package that calls each function on its inputs.
func writeDriver(dir, pkg string, fs []function) error {
	var b strings.Builder
	b.WriteString(strings.Replace(nativeDriver, "package driver", "package "+pkg, 1))
	writeFakes(&b, fs)
	b.WriteString("\nvar huntCalls = []huntCall{\n")
	for i, f := range fs {
		for c, args := range f.Inputs {
			var names, dump, results []string
			for j := range args {
				names = append(names, fmt.Sprintf("a%d", j))
				dump = append(dump, fmt.Sprintf("huntDump(a%d)", j))
			}
			for j := range f.Results {
				results = append(results, fmt.Sprintf("r%d", j))
			}
			fmt.Fprintf(&b, "\t{%d, %d, func(h *huntResult) {", i, c)
			if len(args) != 0 {
				fmt.Fprintf(&b, " %s := %s;", strings.Join(names, ", "), strings.Join(args, ", "))
			}
			if slices.ContainsFunc(f.Params, faked) {
				b.WriteString(" huntAnswers(h);")
			}
			fmt.Fprintf(&b, " h.Args = []huntValue{%s};", strings.Join(dump, ", "))
			fmt.Fprintf(&b, " %s := %s(%s);", strings.Join(results, ", "), f.Name, strings.Join(names, ", "))
			for j := range results {
				results[j] = "huntDump(" + results[j] + ")"
			}
			fmt.Fprintf(&b, " h.Out = []huntValue{%s} }},\n", strings.Join(results, ", "))
		}
	}
	b.WriteString("}\n")
	return os.WriteFile(filepath.Join(dir, driverFile), []byte(b.String()), 0o600)
}

func nameSeed(s string) uint64 {
	h := uint64(14695981039346656037)
	for i := range len(s) {
		h = (h ^ uint64(s[i])) * 1099511628211
	}
	return h
}

// runNative calls the compiled functions on the platform in the environment. It
// leaves out a call that ends the process or takes too long.
func runNative(dir string) ([]call, error) {
	exe := filepath.Join(dir, "calls-"+os.Getenv("GOARCH")+".test")
	out := filepath.Join(dir, "calls-"+os.Getenv("GOARCH")+".json")
	build := exec.Command("go", "test", "-c", "-vet=off", "-o", exe, ".")
	build.Dir = dir
	if text, err := build.CombinedOutput(); err != nil {
		return nil, fmt.Errorf("build compiled Go: %w\n%.3000s", err, text)
	}
	if err := os.RemoveAll(out); err != nil {
		return nil, err
	}
	for from := 0; ; {
		cmd := exec.Command(exe, "-test.run", "^TestHunt$")
		cmd.Dir = dir
		cmd.Env = append(os.Environ(), "HUNT_OUT="+out, fmt.Sprintf("HUNT_FROM=%d", from))
		cmd.WaitDelay = time.Second
		text, err := cmd.CombinedOutput()
		if err == nil {
			break
		}
		started, readErr := os.ReadFile(out + ".at")
		at, numErr := strconv.Atoi(string(started))
		if readErr != nil || numErr != nil || at < from {
			return nil, fmt.Errorf("run compiled Go: %w\n%.3000s", err, text)
		}
		from = at + 1
	}
	data, err := os.ReadFile(out)
	if err != nil {
		return nil, err
	}
	var calls []call
	lines := bufio.NewScanner(bytes.NewReader(data))
	lines.Buffer(nil, 1<<26)
	for lines.Scan() {
		var c call
		if err := json.Unmarshal(lines.Bytes(), &c); err != nil {
			return nil, err
		}
		calls = append(calls, c)
	}
	return calls, lines.Err()
}
