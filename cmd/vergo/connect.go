package main

import (
	"bytes"
	"context"
	_ "embed"
	"errors"
	"flag"
	"fmt"
	"go/format"
	"go/parser"
	"go/token"
	"io"
	"os"
	"path"
	"path/filepath"
	"regexp"
	"runtime/debug"
	"slices"
	"strings"
	"text/template"
	"time"
	"unicode"

	"golang.org/x/mod/modfile"

	"github.com/nickethier/vergo/internal/manifest"
	"github.com/nickethier/vergo/internal/quint"
)

//go:embed connect_test.go.tmpl
var connectSource string

var connectTemplate = template.Must(template.New("connect").Parse(connectSource))

type connectField struct{ Name, Field, Type, Tag, Comment string }

type connectAction struct {
	Name  string
	Picks []connectField
}

// connectRecord is a Go type for a record type that the model names.
type connectRecord struct{ Name, Go, Type, Quint string }

type connectFile struct {
	Package, State, Driver, Test string
	Spec, Module, Invariant      string
	Vars                         []connectField
	Records                      []connectRecord
	Actions                      []connectAction
	Observe                      []string
	UsesITF                      bool
}

type connectReport struct {
	Test     string         `json:"test"`
	Targets  []string       `json:"targets"`
	Model    *quint.Outline `json:"model"`
	Commands []string       `json:"commands"`
}

// connectModule writes a driver for a model and registers both with vergo.yaml.
func connectModule(root string, args []string) (any, string, error) {
	f := flag.NewFlagSet("connect", flag.ContinueOnError)
	f.SetOutput(io.Discard)
	spec := f.String("spec", "", "Quint model")
	invariant := f.String("invariant", "", "invariant of the model")
	main := f.String("module", "", "Quint main module")
	dir := f.String("dir", "", "directory of the Go package")
	if err := f.Parse(args); err != nil {
		return nil, "", moduleError("invalid_arguments", err)
	}
	if f.NArg() != 0 || *spec == "" {
		return nil, "", moduleError("invalid_arguments", errors.New(moduleHelp["connect"]))
	}
	specFile, err := inModule(root, *spec)
	if err != nil {
		return nil, "", moduleError("invalid_arguments", err)
	}
	pkgDir := goDirAbove(root, path.Dir(specFile))
	if *dir != "" {
		if pkgDir, err = inModule(root, *dir); err != nil {
			return nil, "", moduleError("invalid_arguments", err)
		}
		if info, err := os.Stat(filepath.Join(root, pkgDir)); err != nil || !info.IsDir() {
			return nil, "", moduleError("invalid_arguments", fmt.Errorf("-dir %s is not a directory", *dir))
		}
	}

	runner, err := quint.Resolve()
	if err != nil {
		return nil, "", moduleError("quint_unavailable", err)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
	defer cancel()
	if _, err := runner.Version(ctx); err != nil {
		return nil, "", moduleError("quint_unavailable", err)
	}
	model, err := runner.Outline(ctx, filepath.Join(root, specFile), *main, *invariant)
	if err != nil {
		return nil, "", moduleError("model_error", err)
	}
	if *invariant == "" {
		message := "add -invariant with the name of a val in the model that must be true in every state"
		if len(model.Predicates) > 0 {
			message += ". The model has " + strings.Join(model.Predicates, ", ")
		}
		return nil, "", moduleError("invalid_arguments", errors.New(message))
	}

	pkg, err := packageName(root, pkgDir)
	if err != nil {
		return nil, "", moduleError("invalid_package", err)
	}
	relSpec, err := filepath.Rel(filepath.FromSlash(pkgDir), filepath.FromSlash(specFile))
	if err != nil {
		return nil, "", err
	}
	file, err := connectDriver(model)
	if err != nil {
		return nil, "", moduleError("model_error", err)
	}
	file.Package, file.Spec, file.Invariant = pkg, filepath.ToSlash(relSpec), *invariant
	var source bytes.Buffer
	if err := connectTemplate.Execute(&source, file); err != nil {
		return nil, "", err
	}
	code, err := format.Source(source.Bytes())
	if err != nil {
		return nil, "", fmt.Errorf("format the generated test: %w", err)
	}

	id := strings.ReplaceAll(strings.ToLower(model.Module), "_", "-")
	id = strings.Trim(id, "-")
	goPackage := "./" + pkgDir
	if pkgDir == "." {
		goPackage = "."
	}
	targets := []manifest.Target{
		{Name: id + "-model", Engine: engineQuint, Spec: specFile, Module: model.Module, Invariant: *invariant, Observations: model.Observations, Mode: "sim", Samples: defaultSamples, MaxSteps: 25, Seed: "1"},
		{Name: id + "-go", Engine: engineConformance, Package: goPackage, Tests: []string{file.Test}, Implements: []string{id + "-model"}},
	}
	name := path.Join(pkgDir, strings.ToLower(model.Module)+"_mbt_test.go")
	if err := writeConnection(root, name, code, targets); err != nil {
		return nil, "", err
	}

	report := connectReport{Test: name, Targets: []string{targets[0].Name, targets[1].Name}, Model: model}
	var human strings.Builder
	fmt.Fprintf(&human, "Created %s and added %s and %s to vergo.yaml.\n", name, targets[0].Name, targets[1].Name)
	fmt.Fprintf(&human, "The model has %s: %s.\n", count(len(model.Actions), "action"), actionNames(model))
	if names := conditionalActions(model); len(names) > 0 {
		fmt.Fprintf(&human, "\nThe model allows some actions only on a condition: %s. The test never tries what the model does not allow. To check that your code refuses it too, add an action for the refusal to the model. vergo help connect shows how.\n", strings.Join(names, ", "))
	}
	human.WriteString("\nNext, fill in each TODO in that file. Then run:\n\n")
	if !requiresLibrary(root) {
		note, link := linkLibrary(debug.ReadBuildInfo())
		if note != "" {
			fmt.Fprintf(&human, "  %s\n", note)
		}
		report.Commands = append(report.Commands, link, "go mod tidy")
	}
	report.Commands = append(report.Commands, "vergo verify "+strings.Join(report.Targets, " "))
	for _, c := range report.Commands {
		fmt.Fprintf(&human, "  %s\n", c)
	}
	return report, human.String(), nil
}

func count(n int, noun string) string {
	if n == 1 {
		return "1 " + noun
	}
	return fmt.Sprintf("%d %ss", n, noun)
}

func conditionalActions(model *quint.Outline) []string {
	var names []string
	for _, a := range model.Actions {
		if a.Conditional {
			names = append(names, a.Name)
		}
	}
	return names
}

func actionNames(model *quint.Outline) string {
	var names []string
	for _, a := range model.Actions {
		names = append(names, a.Name)
	}
	return strings.Join(names, ", ")
}

// inModule returns a slash-separated path relative to the module root.
func inModule(root, name string) (string, error) {
	rel := name
	if filepath.IsAbs(name) {
		var err error
		if rel, err = filepath.Rel(root, name); err != nil {
			return "", err
		}
	}
	rel = filepath.Clean(rel)
	if !filepath.IsLocal(rel) {
		return "", fmt.Errorf("%s is outside the Go module", name)
	}
	return filepath.ToSlash(rel), nil
}

func goFiles(root, dir string) []string {
	files, _ := filepath.Glob(filepath.Join(root, filepath.FromSlash(dir), "*.go"))
	return files
}

// goDirAbove finds the closest directory with Go code, so that a model can
// live in a directory of its own. Without one, the test goes beside the model.
func goDirAbove(root, dir string) string {
	for d := dir; ; d = path.Dir(d) {
		if len(goFiles(root, d)) > 0 {
			return d
		}
		if d == "." {
			return dir
		}
	}
}

func packageName(root, dir string) (string, error) {
	files := goFiles(root, dir)
	// Prefer the package itself over an external test package.
	slices.SortStableFunc(files, func(a, b string) int {
		test := func(s string) int {
			if strings.HasSuffix(s, "_test.go") {
				return 1
			}
			return 0
		}
		return test(a) - test(b)
	})
	for _, name := range files {
		f, err := parser.ParseFile(token.NewFileSet(), name, nil, parser.PackageClauseOnly)
		if err != nil {
			return "", err
		}
		return f.Name.Name, nil
	}
	base := path.Base(dir)
	if dir == "." {
		base = filepath.Base(root)
	}
	name := strings.Map(func(r rune) rune {
		if unicode.IsLetter(r) || unicode.IsDigit(r) {
			return unicode.ToLower(r)
		}
		return -1
	}, base)
	if !token.IsIdentifier(name) {
		name = "model"
	}
	return name, nil
}

func requiresLibrary(root string) bool {
	data, err := os.ReadFile(filepath.Join(root, "go.mod"))
	if err != nil {
		return false
	}
	mod, err := modfile.ParseLax("go.mod", data, nil)
	if err != nil {
		return false
	}
	return mod.Module != nil && mod.Module.Mod.Path == library ||
		slices.ContainsFunc(mod.Require, func(r *modfile.Require) bool { return r.Mod.Path == library })
}

// writeConnection creates the test first, and removes it if vergo.yaml cannot
// be updated.
func writeConnection(root, name string, code []byte, targets []manifest.Target) error {
	dir, err := os.OpenRoot(root)
	if err != nil {
		return err
	}
	defer dir.Close()
	if err := dir.Mkdir(addLock, 0o700); err != nil {
		return moduleError("manifest_busy", fmt.Errorf("lock %s for connect: %w", manifest.Filename, err))
	}
	defer dir.Remove(addLock)
	created := false
	f, err := manifest.Load(root)
	if errors.Is(err, os.ErrNotExist) {
		if err := manifest.Init(root); err != nil {
			return err
		}
		created = true
		f, err = manifest.Load(root)
	}
	undo := func(err error) error {
		if created {
			err = errors.Join(err, dir.Remove(manifest.Filename))
		}
		return err
	}
	if err != nil {
		return undo(authorManifestError(err))
	}
	for _, t := range targets {
		if err := checkNewTarget(f, t.Name); err != nil {
			return undo(err)
		}
	}
	f.Targets = append(f.Targets, targets...)
	if err := manifest.Validate(f); err != nil {
		return undo(moduleError("model_error", err))
	}
	out, err := dir.OpenFile(filepath.FromSlash(name), os.O_CREATE|os.O_EXCL|os.O_WRONLY, 0o644)
	if errors.Is(err, os.ErrExist) {
		return undo(moduleError("already_connected", fmt.Errorf("%s exists. Edit it, or move it away and run vergo connect again", name)))
	}
	if err != nil {
		return undo(err)
	}
	_, err = out.Write(code)
	if err = errors.Join(err, out.Close()); err == nil {
		err = manifest.SaveAppend(root, f)
	}
	if err != nil {
		return undo(errors.Join(moduleError("connect_failed", err), dir.Remove(filepath.FromSlash(name))))
	}
	return nil
}

var anyType = regexp.MustCompile(`\bany\b`)

// connectDriver chooses Go names and types for a model.
func connectDriver(model *quint.Outline) (*connectFile, error) {
	base := goName(model.Module)
	lower := strings.ToLower(base[:1]) + base[1:]
	file := &connectFile{State: lower + "State", Driver: lower + "Driver", Test: "Test" + base + "MBT", Module: model.Module}
	names := map[string]bool{file.State: true, file.Driver: true}
	for _, r := range model.Records {
		if file.record(r.Type) == nil {
			file.Records = append(file.Records, connectRecord{Name: r.Name, Go: uniqueName(lower+goName(r.Name), names), Quint: r.Type.String()})
		}
	}
	used := map[string]bool{}
	shared := map[string]int{}
	for _, v := range model.Vars {
		shared[quint.ShortName(v.Name)]++
	}
	fields := map[string]bool{}
	for _, v := range model.Vars {
		name := quint.ShortName(v.Name)
		field := connectField{Name: name, Field: uniqueName(goName(name), fields), Type: file.goType(v.Type, "json", used)}
		switch {
		case shared[name] > 1:
			field.Tag = fmt.Sprintf("`json:%q`", v.Name)
		case field.Field != goName(name) || !plainName(name):
			field.Tag = fmt.Sprintf("`json:%q`", name)
		}
		field.Comment = file.typeComment(v.Type)
		file.UsesITF = file.UsesITF || strings.Contains(field.Type, "itf.")
		file.Vars = append(file.Vars, field)
	}
	for _, a := range model.Actions {
		action := connectAction{Name: a.Name}
		fields := map[string]bool{}
		for _, p := range a.Picks {
			field := connectField{Name: p.Name, Field: uniqueName(goName(p.Name), fields), Type: file.goType(p.Type, "quint", used)}
			tag := ""
			if field.Field != goName(p.Name) || !plainName(p.Name) {
				tag = p.Name
			}
			if p.Type.Kind == "set" && p.Type.Elem != nil {
				field.Type, tag = "[]"+file.goType(*p.Type.Elem, "quint", used), p.Name+",set"
			}
			// Without named records, the whole type is in view.
			if anyType.MatchString(new(connectFile).goType(p.Type, "quint", nil)) {
				return nil, fmt.Errorf("action %q: Quint gives nondet %s no definite type", a.Name, p.Name)
			}
			if tag != "" {
				field.Tag = fmt.Sprintf("`quint:%q`", tag)
			}
			field.Comment = file.typeComment(p.Type)
			file.UsesITF = file.UsesITF || strings.Contains(field.Type, "itf.")
			action.Picks = append(action.Picks, field)
		}
		file.Actions = append(file.Actions, action)
	}
	// A record can use another one, which is then needed too.
	for done := false; !done; {
		done = true
		for i := range file.Records {
			r := &file.Records[i]
			if r.Type != "" || !used[r.Go] {
				continue
			}
			for _, m := range model.Records {
				if m.Name == r.Name && m.Type.String() == r.Quint {
					r.Type = file.recordType(m.Type, "", used)
					done = false
				}
			}
		}
	}
	file.Records = slices.DeleteFunc(file.Records, func(r connectRecord) bool { return r.Type == "" })
	for _, r := range file.Records {
		file.UsesITF = file.UsesITF || strings.Contains(r.Type, "itf.")
	}
	return file, nil
}

// record finds the Go type for a record type that the model names.
func (file *connectFile) record(t quint.Type) *connectRecord {
	for i := range file.Records {
		if file.Records[i].Quint == t.String() {
			return &file.Records[i]
		}
	}
	return nil
}

// typeComment shows a type as the model writes it.
func (file *connectFile) typeComment(t quint.Type) string {
	switch t.Kind {
	case "int", "bool", "str":
		return ""
	}
	if t.Kind == "rec" && file.record(t) != nil {
		return ""
	}
	text := t.String()
	// A record that holds another one is longer, so it goes first.
	records := slices.SortedFunc(slices.Values(file.Records), func(a, b connectRecord) int { return len(b.Quint) - len(a.Quint) })
	for _, r := range records {
		text = strings.ReplaceAll(text, r.Quint, r.Name)
	}
	return text
}

// goType names a Go type that pkg/itf converts to and from t. Tags in structs
// use key, which is json for a snapshot, quint for picks and empty for both.
// It records the named types that it used.
func (file *connectFile) goType(t quint.Type, key string, used map[string]bool) string {
	switch t.Kind {
	case "int", "bool":
		return t.Kind
	case "str":
		return "string"
	case "set":
		return "itf.Set"
	case "tup":
		return "itf.Tuple"
	case "sum":
		return "itf.Variant"
	case "list":
		if t.Elem != nil {
			return "[]" + file.goType(*t.Elem, key, used)
		}
	case "fun":
		if t.Arg != nil && t.Res != nil {
			switch t.Arg.Kind {
			case "str", "int", "bool":
				return "map[" + file.goType(*t.Arg, key, used) + "]" + file.goType(*t.Res, key, used)
			}
			return "itf.Map"
		}
	case "rec":
		if r := file.record(t); r != nil {
			used[r.Go] = true
			return r.Go
		}
		return file.recordType(t, key, used)
	}
	return "any"
}

func (file *connectFile) recordType(t quint.Type, key string, used map[string]bool) string {
	var b strings.Builder
	b.WriteString("struct {\n")
	seen := map[string]bool{}
	for _, f := range t.Fields.All() {
		field := uniqueName(goName(f.Name), seen)
		fmt.Fprintf(&b, "%s %s", field, file.goType(f.Type, key, used))
		if field != goName(f.Name) || !plainName(f.Name) {
			if key == "" {
				fmt.Fprintf(&b, " `json:%q quint:%q`", f.Name, f.Name)
			} else {
				fmt.Fprintf(&b, " `%s:%q`", key, f.Name)
			}
		}
		b.WriteString("\n")
	}
	b.WriteString("}")
	return b.String()
}

// goName makes an exported Go name.
func goName(name string) string {
	var b strings.Builder
	upper := true
	for _, r := range name {
		if r == '_' {
			upper = true
			continue
		}
		if upper {
			r = unicode.ToUpper(r)
		}
		upper = false
		b.WriteRune(r)
	}
	s := b.String()
	switch {
	case s == "Id":
		return "ID"
	case s == "" || !unicode.IsLetter(rune(s[0])):
		return "X" + s
	}
	return s
}

// plainName reports whether pkg/itf maps goName(name) back to name by itself.
func plainName(name string) bool {
	if strings.Contains(name, "_") || !unicode.IsLower(rune(name[0])) {
		return false
	}
	return len(name) == 1 || !unicode.IsUpper(rune(name[1]))
}

func uniqueName(name string, seen map[string]bool) string {
	for seen[name] {
		name += "_"
	}
	seen[name] = true
	return name
}
