package main

import (
	"fmt"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"time"

	"github.com/nickethier/vergo/internal/core"
)

var familyComment = regexp.MustCompile(`(?m)//([a-z0-9,]+)$`)

// report writes the summary and each kind of finding as Markdown.
func (s *summary) report() string {
	var b strings.Builder
	line := func(format string, args ...any) { fmt.Fprintf(&b, format+"\n", args...) }
	kinds := s.kinds()
	seeds := fmt.Sprint(s.seeds[0])
	if n := len(s.seeds); n > 1 {
		seeds += fmt.Sprintf(" to %d", s.seeds[n-1])
	}
	line("# Generated functions against their models\n")
	line("- seeds: %s, in %s", seeds, s.time.Round(time.Second))
	line("- functions: %d generated, %d accepted, %d of them with three or more statements, %d with two or more families", s.generated, s.accepted, s.accepted-s.short, s.combined)
	line("- calls compared: %d by the evaluator in Go, %d in Lean, %d unfinished; %d models did not run in Lean", s.calls["eval"], s.calls["lean"], s.unfinished, s.notInLean)
	var families []string
	for _, f := range rules.families {
		families = append(families, fmt.Sprintf("%s %d", f, s.families[f]))
	}
	line("- accepted functions by family: %s", strings.Join(families, ", "))
	line("- wrong models: %d functions of %d kinds", len(s.findings), len(kinds))
	line("- errors of the tool: %d", len(s.errs))
	for i, fs := range kinds {
		f := smallest(fs)
		line("\n## Wrong model %d\n", i+1)
		line("%s", f.describe())
		again := map[uint64]bool{}
		var seeds []string
		for _, f := range fs {
			if !again[f.seed] {
				again[f.seed] = true
				seeds = append(seeds, fmt.Sprint(f.seed))
			}
		}
		line("\nFunctions with it: %d, from -seed %s.\n", len(fs), strings.Join(seeds[:min(5, len(seeds))], ", "))
		line("```go\n%s```", f.program())
	}
	if len(s.unread) != 0 {
		line("\n## Models that did not run in Lean\n")
	}
	for _, text := range s.unread {
		line("- %s", text)
	}
	for _, err := range s.errs {
		line("\n## Error of the tool\n\n```\n%s\n```", err)
	}
	return b.String()
}

func smallest(fs []*finding) *finding {
	return slices.MinFunc(fs, func(a, b *finding) int { return len(a.src) - len(b.src) })
}

// write puts the report and a package for each kind of finding in a directory.
func (s *summary) write(dir string) error {
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return err
	}
	if err := os.WriteFile(filepath.Join(dir, "report.md"), []byte(s.report()), 0o644); err != nil {
		return err
	}
	// Each kind can have another number after the next round, and the files of
	// this run are replaced. There are never fewer kinds than before.
	for i, fs := range s.kinds() {
		to := filepath.Join(dir, fmt.Sprintf("wrong%d", i+1))
		if err := os.MkdirAll(to, 0o755); err != nil {
			return err
		}
		for name, text := range map[string]string{"go.mod": "module x\n\ngo 1.26\n", "wrong.go": smallest(fs).program()} {
			if err := os.WriteFile(filepath.Join(to, name), []byte(text), 0o644); err != nil {
				return err
			}
		}
	}
	return nil
}

// describe says what the call gives in Go and in the model.
func (f *finding) describe() string {
	c := f.example.call
	args := f.goValues(c.Args, f.function.Params)
	want := "panics"
	if c.Panic == "" {
		want = "returns " + f.goValues(c.Out, f.function.Results)
	}
	got := "gives " + f.example.got
	switch {
	case f.example.got == "panic":
		got = "panics"
	case f.route == "rule" && c.Panic == "":
		got = "does not return that"
	case f.route == "rule":
		got = "returns something"
	case len(f.example.results) == len(f.function.Results):
		got = "returns " + f.goValues(f.example.results, f.function.Results)
	}
	by := map[string]string{"eval": "evaluated in Go", "lean": "run in Lean"}[f.by]
	if len(c.Answers) != 0 {
		var answers []string
		for name, parts := range c.Answers {
			answers = append(answers, fmt.Sprintf("%s: %v", name, parts))
		}
		slices.Sort(answers)
		args += "`, where the calls to outside code return `" + strings.Join(answers, "; ")
	}
	return fmt.Sprintf("`F(%s)` %s. The model %s (%s, %s, %s).", args, want, got, f.platform, f.route, by)
}

func (f *finding) goValues(vs []core.Value, ts []types.Type) string {
	var out []string
	for i, t := range ts {
		out = append(out, f.goValue(vs[i], t))
	}
	return strings.Join(out, ", ")
}

// goValue writes a value of one of the types in signature.
func (f *finding) goValue(v core.Value, t types.Type) string {
	switch u := t.Underlying().(type) {
	case *types.Slice:
		var out []string
		for _, w := range v.Slice {
			out = append(out, f.goValue(core.Value{Word: w}, u.Elem()))
		}
		return localName(t) + "{" + strings.Join(out, ", ") + "}"
	case *types.Interface:
		return localName(t)
	case *types.Basic:
		if u.Kind() == types.String {
			var b []byte
			for _, w := range v.Slice {
				b = append(b, byte(w))
			}
			return strconv.Quote(string(b))
		}
		if f.platform == "386" {
			return strconv.FormatInt(int64(int32(v.Word)), 10)
		}
		return strconv.FormatInt(int64(v.Word), 10)
	}
	return fmt.Sprint(v)
}

// program returns a complete file with the function and what it uses.
func (f *finding) program() string {
	src := rename(plainSource(f.src), "F")
	text := strings.TrimSpace(usedPrelude(src)) + "\n\n" + src
	out, err := format.Source([]byte(fileText("\n" + strings.TrimLeft(text, "\n"))))
	if err != nil {
		return src
	}
	return string(out)
}

// usedPrelude returns the declarations of the prelude that a function needs. It
// goes by names alone, so it can return a few more.
func usedPrelude(src string) string {
	files := newFiles()
	prelude, err := parser.ParseFile(files, "", prelude, parser.SkipObjectResolution)
	if err != nil {
		panic(err)
	}
	used := map[string]bool{"Error": true, "area": true, "sealed": true}
	use := func(text string) {
		for _, w := range identifiers.FindAllString(text, -1) {
			used[w] = true
		}
	}
	use(src)
	var decls []declaration
	for _, d := range prelude.Decls {
		decls = append(decls, declarations(files, d)...)
	}
	for again := true; again; {
		again = false
		for i := range decls {
			if d := &decls[i]; !d.used && used[d.name] && (d.of == "" || used[d.of]) {
				d.used, again = true, true
				use(d.text)
			}
		}
	}
	var b strings.Builder
	for i, d := range decls {
		// The constants of one block come together.
		same := func(e declaration) bool { return e.used && e.text == d.text }
		if d.used && !slices.ContainsFunc(decls[:i], same) {
			b.WriteString(d.text + "\n\n")
		}
	}
	return b.String()
}

var identifiers = regexp.MustCompile(`\w+`)

type declaration struct {
	name, of string // of is the type of a method
	text     string
	used     bool
}

func declarations(files *token.FileSet, d ast.Decl) []declaration {
	text := func(n ast.Node) string { return prelude[files.Position(n.Pos()).Offset:files.Position(n.End()).Offset] }
	switch d := d.(type) {
	case *ast.FuncDecl:
		out := declaration{name: d.Name.Name, text: text(d)}
		if d.Recv != nil {
			out.of = identifiers.FindString(text(d.Recv.List[0].Type))
		}
		return []declaration{out}
	case *ast.GenDecl:
		var out []declaration
		for _, s := range d.Specs {
			switch s := s.(type) {
			case *ast.TypeSpec:
				out = append(out, declaration{name: s.Name.Name, text: "type " + text(s)})
			case *ast.ValueSpec:
				for _, name := range s.Names {
					if d.Tok == token.CONST {
						out = append(out, declaration{name: name.Name, text: text(d)})
					} else {
						out = append(out, declaration{name: name.Name, text: "var " + text(s)})
					}
				}
			}
		}
		return out
	}
	return nil
}
