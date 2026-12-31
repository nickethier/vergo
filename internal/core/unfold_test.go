package core

import (
	"errors"
	"fmt"
	"go/types"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

// lastWay has functions that only the last of the foldWays can rewrite.
var lastWay = map[string]bool{"QuietLogger": true, "NilHandler": true, "ListOfSteps": true, "LoggedArguments": true, "NilLoggerArguments": true, "SwitchedLogger": true}

// The code that Vergo writes for a function has to do the same as the function.
// This runs both as compiled Go, with the same inputs.
func TestUnfoldedCode(t *testing.T) {
	cfg := packageConfig("testdata/unfolded")
	cfg.Mode = packages.LoadAllSyntax
	ps, err := packages.Load(&cfg, ".")
	if err != nil {
		t.Fatal(err)
	}
	prog, _ := ssautil.AllPackages(ps, ssa.InstantiateGenerics)
	table := sourcesOf(ps, cfg).sources
	scope := ps[0].Types.Scope()
	var code, tests strings.Builder
	imports := map[string]string{}
	qualifier := func(p *types.Package) string {
		if p.Path() == ps[0].Types.Path() {
			return ""
		}
		imports[p.Path()] = p.Name()
		return p.Name()
	}
	for _, name := range scope.Names() {
		f, ok := scope.Lookup(name).(*types.Func)
		if !ok || !f.Exported() {
			continue
		}
		accepted := false
		for i, how := range foldWays {
			source, h, _, err := table.unfoldedSource(prog, f, how)
			if err != nil && !errors.Is(err, errUnfold) {
				t.Errorf("%s: expected a refusal of the rewrite, got %v", name, err)
			}
			switch refuse := strings.HasPrefix(name, "No"); {
			case refuse == (err != nil), name == "NoState":
			case refuse, !how.outside && !lastWay[name], how.outside && !accepted:
				t.Errorf("%s (%+v): %v", name, how, err)
			}
			if err != nil {
				continue
			}
			accepted = true
			made := fmt.Sprintf("%s_%d", name, i)
			_, source, _ = strings.Cut(source, "\n\n")
			for used, o := range h.scope {
				word := regexp.MustCompile(`\b` + used + `\b`)
				if n, ok := o.(*types.TypeName); ok {
					fmt.Fprintf(&code, "type %s_%s = %s\n", used, made, types.TypeString(n.Type(), qualifier))
					source = word.ReplaceAllString(source, used+"_"+made)
				} else {
					real := h.real[o]
					text := real.Name()
					if q := qualifier(real.Pkg()); q != "" {
						text = q + "." + text
					}
					source = word.ReplaceAllString(source, text)
				}
			}
			code.WriteString(strings.Replace(source, "func "+name+"(", "func "+made+"(", 1))
			fmt.Fprintf(&tests, "\tcompare(t, %q, %s, %s)\n", made, name, made)
		}
	}
	if t.Failed() {
		return
	}
	dir := t.TempDir()
	if err := os.CopyFS(dir, os.DirFS("testdata/unfolded")); err != nil {
		t.Fatal(err)
	}
	head := "package unfolded\n\nimport (\n"
	for path := range imports {
		head += fmt.Sprintf("\t%q\n", path)
	}
	for name, text := range map[string]string{
		"go.mod":       "module unfolded\n\ngo 1.26\n",
		"made.go":      head + ")\n\n" + allowUnused(code.String()),
		"both_test.go": comparison + "\nfunc TestBoth(t *testing.T) {\n" + tests.String() + "}\n",
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	// Go 1.27.5 gets NoEscapedResult wrong if it inlines calls.
	for _, flag := range []string{"-gcflags=", "-gcflags=-l"} {
		cmd := exec.Command("go", "test", "-vet=off", "-timeout=2m", flag, ".")
		cmd.Dir = dir
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("%s: %v\n%s", flag, err, out)
		}
	}
}

// Before Go 1.22, all passes of a loop share its variables.
func TestUnfoldedOldLoops(t *testing.T) {
	cfg := packageConfig("testdata/unfolded_old")
	cfg.Mode = packages.LoadAllSyntax
	ps, err := packages.Load(&cfg, ".")
	if err != nil {
		t.Fatal(err)
	}
	prog, _ := ssautil.AllPackages(ps, ssa.InstantiateGenerics)
	f := ps[0].Types.Scope().Lookup("SharedVariable").(*types.Func)
	for _, how := range foldWays {
		if source, _, _, err := sourcesOf(ps, cfg).sources.unfoldedSource(prog, f, how); err == nil {
			t.Errorf("accepted:\n%s", source)
		}
	}
}

// allowUnused adds a use of each variable, which Vergo's own type check does not
// ask for.
func allowUnused(code string) string {
	code = regexp.MustCompile(`(?m)^for ((?:\w+, )*\w+) := range .*\{$`).ReplaceAllStringFunc(code, func(line string) string {
		names, _, _ := strings.Cut(strings.TrimPrefix(line, "for "), " := ")
		for _, name := range strings.Split(names, ", ") {
			if name != "_" {
				line += "\n_ = " + name
			}
		}
		return line
	})
	code = regexp.MustCompile(`(?m)^var (\w+) .*$`).ReplaceAllString(code, "$0; _ = $1")
	return regexp.MustCompile(`(?m)^((?:\w+, )*\w+) := (.*)$`).ReplaceAllStringFunc(code, func(line string) string {
		names, _, _ := strings.Cut(line, " := ")
		if strings.HasSuffix(line, "{") {
			return line // the body of a function literal follows
		}
		for _, name := range strings.Split(names, ", ") {
			if name != "_" {
				line += "; _ = " + name
			}
		}
		return line
	})
}

const comparison = `package unfolded

import (
	"fmt"
	"math/rand"
	"reflect"
	"testing"
	"testing/quick"
)

func compare(t *testing.T, name string, a, b any) {
	run := func(f any, seed int64) (out string) {
		defer func() {
			if recover() != nil {
				out = "panic"
			}
		}()
		r := rand.New(rand.NewSource(seed))
		v := reflect.ValueOf(f)
		var args []reflect.Value
		for i := range v.Type().NumIn() {
			at := v.Type().In(i)
			x, _ := quick.Value(at, r)
			if k := at.Kind(); r.Intn(4) != 0 && k == reflect.Int {
				x = reflect.ValueOf(r.Intn(12) - 3)
			}
			if s, ok := x.Interface().([]int); ok {
				s = s[:min(len(s), r.Intn(7))]
				for i := range s {
					s[i] = r.Intn(8) - 3
				}
				x = reflect.ValueOf(s)
			}
			if at.Kind() == reflect.String && r.Intn(3) == 0 {
				x = reflect.ValueOf([]string{"", "x", "a", "s"}[r.Intn(4)])
			}
			args = append(args, x)
		}
		for _, x := range v.Call(args) {
			out += fmt.Sprintf("%#v;", x.Interface())
		}
		return out
	}
	seen := map[string]bool{}
	for seed := range int64(400) {
		x, y := run(a, seed), run(b, seed)
		if x != y {
			t.Errorf("%s: seed %d: Go has %s and the copy has %s", name, seed, x, y)
			return
		}
		seen[x] = true
	}
	if len(seen) < 2 && !seen["panic"] {
		t.Errorf("%s: every input gives %v", name, seen)
	}
}
`
