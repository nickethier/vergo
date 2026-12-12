package main

import (
	"bytes"
	"errors"
	"flag"
	"fmt"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"io"
	"maps"
	"os"
	"path"
	"path/filepath"
	"regexp"
	"slices"
	"strings"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/evidence"
	"github.com/nickethier/vergo/internal/manifest"
	"golang.org/x/tools/go/packages"
)

type authorReport struct {
	manifest.Target
	IntBits           int               `json:"int_bits"`
	GoDeclarations    []goDeclaration   `json:"go_declarations"`
	LeanSignature     string            `json:"lean_signature"`
	DomainAssumptions []string          `json:"domain_assumptions"`
	ModelAssumptions  map[string]string `json:"model_assumptions"`
	Obligations       []core.Obligation `json:"obligations"`
	MissingFiles      []string          `json:"missing_files,omitempty"`
	Created           []string          `json:"created,omitempty"`
}

type goDeclaration struct {
	Function      string        `json:"function"`
	Declaration   string        `json:"declaration"`
	Location      core.Location `json:"location"`
	LeanSignature string        `json:"lean_signature,omitempty"`
}

type authorOptions struct {
	target   manifest.Target
	machine  string
	selector string
}

const addUsage = "vergo add PACKAGE:FUNCTION --name ID (or vergo add PACKAGE --machine Type.Method,Type.Other --name ID)"
const explainUsage = "vergo explain ID (or vergo explain PACKAGE:FUNCTION)"

func parseAuthorOptions(action string, args []string) (authorOptions, error) {
	a := authorOptions{target: manifest.Target{Engine: "lean"}}
	t := &a.target
	f := flag.NewFlagSet(action, flag.ContinueOnError)
	f.SetOutput(io.Discard)
	f.StringVar(&t.Profile, "profile", "", "Lean profile (default auto)")
	f.StringVar(&t.Spec, "spec", "", "built-in specification")
	f.StringVar(&a.machine, "machine", "", "comma-separated Type.Method names")
	usage := explainUsage
	if action == "add" {
		usage = addUsage
		f.StringVar(&t.Name, "name", "", "manifest target ID")
		f.StringVar(&t.Contract, "contract", "", "existing module-relative contract")
		f.StringVar(&t.Proof, "proof", "", "existing module-relative proof")
		f.Func("helper-proof", "existing module-relative helper proof (repeatable)", func(s string) error {
			t.HelperProofs = append(t.HelperProofs, s)
			return nil
		})
	}
	for len(args) > 0 {
		if err := f.Parse(args); err != nil {
			return a, err
		}
		if f.NArg() == 0 {
			break
		}
		if a.selector != "" || f.Arg(0) == "" {
			return a, errors.New(usage)
		}
		a.selector, args = f.Arg(0), f.Args()[1:]
	}
	if a.selector == "" || action == "add" && t.Name == "" {
		return a, errors.New(usage)
	}
	return a, nil
}

// parseSelector sets the code identity independently of a manifest target ID.
func (a *authorOptions) parseSelector() error {
	t := &a.target
	pkg, fn, hasFunc := strings.Cut(a.selector, ":")
	if a.machine != "" && hasFunc {
		return errors.New("--machine replaces the function selector")
	}
	if pkg == "" || strings.HasPrefix(pkg, "-") || strings.ContainsAny(pkg, " \r\n\t=@\\") || strings.Contains(pkg, "...") {
		return fmt.Errorf("expected one package, got %q", pkg)
	}
	t.Package = pkg
	if a.machine != "" {
		for _, method := range strings.Split(a.machine, ",") {
			t.Machine = append(t.Machine, strings.TrimSpace(method))
		}
		if t.Profile != "" && t.Profile != "auto" || t.Spec != "" {
			return errors.New("--machine requires the auto profile")
		}
	} else if !hasFunc || fn == "" {
		return errors.New(addUsage)
	} else {
		t.Func = fn
	}
	if t.Profile == "" {
		t.Profile = "auto"
	}
	return nil
}

const addLock = ".vergo-add.lock"

func addModule(root string, args []string) (any, string, error) {
	a, err := parseAuthorOptions("add", args)
	if err != nil {
		return nil, "", moduleError("invalid_arguments", err)
	}
	if err = a.parseSelector(); err != nil {
		return nil, "", moduleError("invalid_arguments", err)
	}
	t := &a.target
	sharedContract, existingProof := t.Contract != "", t.Proof != ""
	scaffoldDir := path.Join("verify", t.Name)
	if !sharedContract && (t.Profile == "auto" || t.Profile == "scalar" || t.Profile == "byte-loop") {
		t.Contract = path.Join(scaffoldDir, "Contract.lean")
	} else if sharedContract {
		t.Contract = filepath.ToSlash(filepath.Clean(t.Contract))
	}
	if !existingProof {
		t.Proof = path.Join(scaffoldDir, "Proof.lean")
	} else {
		t.Proof = filepath.ToSlash(filepath.Clean(t.Proof))
	}
	if err := manifest.Validate(&manifest.File{Version: 1, Targets: []manifest.Target{*t}}); err != nil {
		return nil, "", moduleError("invalid_arguments", err)
	}
	if t.Contract == t.Proof {
		return nil, "", moduleError("invalid_arguments", errors.New("contract and proof must use different files"))
	}
	f, err := manifest.Load(root)
	if err != nil {
		return nil, "", authorManifestError(err)
	}
	if err := checkNewTarget(f, t.Name); err != nil {
		return nil, "", err
	}
	dir, err := os.OpenRoot(root)
	if err != nil {
		return nil, "", err
	}
	defer dir.Close()
	if sharedContract {
		if err := authorRegularFile(dir, t.Contract); err != nil {
			return nil, "", err
		}
	}
	if existingProof {
		if err := authorRegularFile(dir, t.Proof); err != nil {
			return nil, "", err
		}
	}

	r, err := inspectAuthor(root, *t, dir)
	if err != nil {
		return r, "", err
	}

	// Hold the lock only during mutation. A concurrent add may have saved
	// targets while extraction was running.
	if err := dir.Mkdir(addLock, 0700); err != nil {
		return nil, "", moduleError("manifest_busy", fmt.Errorf("lock %s for add: %w", manifest.Filename, err))
	}
	defer dir.Remove(addLock)
	f, err = manifest.Load(root)
	if err != nil {
		return nil, "", authorManifestError(err)
	}
	if err := checkNewTarget(f, t.Name); err != nil {
		return nil, "", err
	}
	f.Targets = append(f.Targets, r.Target)

	created, err := writeAuthorScaffold(dir, r, !sharedContract && t.Contract != "", !existingProof)
	if err != nil {
		return nil, "", err
	}
	if err := manifest.SaveAppend(root, f); err != nil {
		return nil, "", errors.Join(moduleError("manifest_write_failed", err), removeAuthorFiles(dir, created))
	}
	r.Created = created
	var msg strings.Builder
	fmt.Fprintf(&msg, "Added %s for %s\n", r.Name, r.identity())
	for _, file := range created {
		fmt.Fprintf(&msg, "Created incomplete %s\n", file)
	}
	if sharedContract {
		fmt.Fprintf(&msg, "Using existing contract %s\n", r.Contract)
	}
	if existingProof {
		fmt.Fprintf(&msg, "Using existing proof %s\n", r.Proof)
	}
	fmt.Fprintf(&msg, "Review the signature and obligations with vergo explain %s\n", r.Name)
	return r, msg.String(), nil
}

func checkNewTarget(f *manifest.File, name string) error {
	if slices.ContainsFunc(f.Targets, func(t manifest.Target) bool { return t.Name == name }) {
		return moduleError("target_exists", fmt.Errorf("target %q already exists in %s. Run vergo explain %s", name, manifest.Filename, name))
	}
	return nil
}

func authorManifestError(err error) error {
	if errors.Is(err, os.ErrNotExist) {
		return moduleError("manifest_missing", fmt.Errorf("run vergo init to create %s: %w", manifest.Filename, err))
	}
	return moduleError("invalid_manifest", err)
}

func authorRegularFile(dir *os.Root, name string) error {
	info, err := dir.Stat(name)
	if err != nil {
		code := "file_unavailable"
		if errors.Is(err, os.ErrNotExist) {
			code = "missing_file"
		}
		return moduleError(code, fmt.Errorf("open module-relative file %s: %w", name, err))
	}
	if !info.Mode().IsRegular() {
		return moduleError("invalid_file", fmt.Errorf("%s must be a regular file", name))
	}
	return nil
}

func writeAuthorScaffold(dir *os.Root, r *authorReport, contract, proof bool) ([]string, error) {
	type scaffold struct{ file, text string }
	var pending []scaffold
	if contract {
		var content strings.Builder
		content.WriteString("import Model\n\n")
		fmt.Fprintf(&content, "-- Go target %s\n-- %s\n", r.identity(), r.LeanSignature)
		for _, rule := range r.DomainAssumptions {
			fmt.Fprintf(&content, "-- %s\n", rule)
		}
		content.WriteString("-- Replace False with the property you want to verify, including its input domain.\n")
		content.WriteString("def Contract : Prop :=\n  False\n")
		pending = append(pending, scaffold{r.Contract, content.String()})
	}
	if proof {
		content := "import Contract\n\n" +
			"theorem proved : Contract := by\n" +
			"  fail \"Incomplete proof. Replace this tactic with a proof of Contract.\"\n"
		pending = append(pending, scaffold{r.Proof, content})
	}
	var created []string
	for _, item := range pending {
		if err := dir.MkdirAll(filepath.Dir(item.file), 0755); err != nil {
			return nil, errors.Join(moduleError("scaffold_write_failed", err), removeAuthorFiles(dir, created))
		}
		f, err := dir.OpenFile(item.file, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0644)
		if err != nil {
			code := "scaffold_write_failed"
			if errors.Is(err, os.ErrExist) {
				code = "file_exists"
			}
			return nil, errors.Join(moduleError(code, fmt.Errorf("create %s: %w", item.file, err)), removeAuthorFiles(dir, created))
		}
		created = append(created, item.file)
		_, err = f.WriteString(item.text)
		if err = errors.Join(err, f.Close()); err != nil {
			return nil, errors.Join(moduleError("scaffold_write_failed", err), removeAuthorFiles(dir, created))
		}
	}
	return created, nil
}

func removeAuthorFiles(dir *os.Root, files []string) error {
	var err error
	for _, file := range files {
		err = errors.Join(err, dir.Remove(file))
	}
	return err
}

func explainModule(root string, args []string) (any, string, error) {
	a, err := parseAuthorOptions("explain", args)
	if err != nil {
		return nil, "", moduleError("invalid_arguments", err)
	}
	if strings.Contains(a.selector, ":") || a.machine != "" {
		if err := a.parseSelector(); err != nil {
			return nil, "", moduleError("invalid_arguments", err)
		}
	} else {
		if a.target.Profile != "" || a.target.Spec != "" {
			return nil, "", moduleError("invalid_arguments", errors.New("--profile and --spec require a package-qualified selector"))
		}
		f, err := manifest.Load(root)
		if err != nil {
			return nil, "", authorManifestError(err)
		}
		idx := slices.IndexFunc(f.Targets, func(t manifest.Target) bool { return t.Name == a.selector })
		if idx < 0 {
			return nil, "", moduleError("target_not_found", fmt.Errorf("no target %q in %s. Use vergo explain PACKAGE:FUNCTION for an unregistered function", a.selector, manifest.Filename))
		}
		a.target = f.Targets[idx]
	}
	r, err := inspectAuthor(root, a.target, nil)
	if err != nil {
		return r, "", err
	}
	if r.Name != "" {
		dir, err := os.OpenRoot(root)
		if err != nil {
			return nil, "", err
		}
		defer dir.Close()
		files := []string{r.Contract, r.Proof}
		for _, helper := range r.HelperProofs {
			if _, file, named := strings.Cut(helper, "="); named {
				files = append(files, file)
			} else {
				files = append(files, helper)
			}
		}
		for _, file := range files {
			if file != "" && authorRegularFile(dir, file) != nil {
				r.MissingFiles = append(r.MissingFiles, file)
			}
		}
	}
	return r, r.describe(), nil
}

// An open module directory enables add-time checks for existing helper proofs.
// Explain only inspects Go and the generated model, even when inputs are missing.
func inspectAuthor(root string, t manifest.Target, dir *os.Root) (*authorReport, error) {
	names := t.Machine
	if len(names) == 0 {
		names = []string{t.Func}
	}
	// Load cheap file metadata for declaration text and source paths. Core
	// builds the typed SSA graph separately to confirm the model can render.
	ps, err := packages.Load(&packages.Config{
		Dir: root, Mode: packages.NeedName | packages.NeedFiles | packages.NeedCompiledGoFiles | packages.NeedImports | packages.NeedDeps,
		Env: append(os.Environ(), "GOPACKAGESDRIVER=off"),
	}, t.Package)
	if err != nil {
		return nil, moduleError("package_load_error", err)
	}
	if len(ps) != 1 || ps[0].PkgPath == "" {
		return nil, moduleError("package_load_error", fmt.Errorf("%q: expected one Go package. Try vergo scan", t.Package))
	}
	pkg := ps[0]
	if len(pkg.Errors) > 0 {
		return nil, moduleError("package_load_error", authorSourceError(root, nil, pkg.Errors[0]))
	}
	t.Package = pkg.PkgPath
	r := &authorReport{
		Target: t, GoDeclarations: make([]goDeclaration, len(names)),
		DomainAssumptions: []string{}, Obligations: []core.Obligation{},
	}
	if err := loadAuthorDeclarations(root, pkg, names, r.GoDeclarations); err != nil {
		return r, err
	}
	roots, err := core.LoadRoots(root, t.Package, names)
	if err != nil {
		return r, moduleError("unsupported_target", authorSourceError(root, r.GoDeclarations, err))
	}
	p := roots[0]
	r.IntBits, r.ModelAssumptions = p.Bits, core.ModelAssumptions(roots)
	kind, err := contractKind(t.Profile, t.Spec, p)
	if err != nil {
		return r, moduleError("unsupported_target", err)
	}
	var model string
	if len(t.Machine) != 0 {
		model, err = core.RenderMachine(roots)
	} else {
		model, err = core.Render(p, kind)
	}
	if err != nil {
		return r, moduleError("unsupported_target", err)
	}

	if dir != nil {
		deps, err := helpersFor(kind, p, evidence.Manifest{}, false)
		if err != nil {
			return r, moduleError("unsupported_target", err)
		}
		helpers, err := helperProofPaths(t.HelperProofs, deps)
		if err != nil {
			return r, moduleError("invalid_arguments", err)
		}
		if len(helpers) == 0 && len(deps) != 0 {
			return r, moduleError("missing_file", fmt.Errorf("supply a --helper-proof for %s", deps[0].name))
		}
		for _, proof := range helpers {
			if err := authorRegularFile(dir, proof); err != nil {
				return r, err
			}
		}
	}

	sites := core.Obligations(p)
	if len(t.Machine) != 0 {
		sites = core.MachineObligations(roots)
		r.LeanSignature = strings.Replace(lastLeanDeclaration(model, "dispatch"), "dispatch", "Machine.dispatch", 1)
		if r.LeanSignature == "" {
			return r, moduleError("signature_unavailable", errors.New("no generated Lean dispatch signature"))
		}
	}
	for i, p := range roots {
		body := model
		if len(t.Machine) != 0 {
			ns := core.TransitionNamespace(p)
			_, body, _ = strings.Cut(body, "\nnamespace "+ns+"\n")
			body, _, _ = strings.Cut(body, "\nend "+ns+"\n")
		}
		sig := lastLeanDeclaration(body, "implementation")
		if sig == "" {
			return r, moduleError("signature_unavailable", fmt.Errorf("no generated Lean signature for %s", p.Function))
		}
		if len(t.Machine) == 0 {
			r.LeanSignature = sig
		} else {
			r.GoDeclarations[i].LeanSignature = strings.Replace(sig, "implementation", "Machine."+core.TransitionNamespace(p)+".implementation", 1)
		}
		r.DomainAssumptions = append(r.DomainAssumptions, authorDomain(p, sig, len(t.Machine) != 0)...)
	}
	sourceFiles := authorSourceFiles(pkg)
	for _, site := range sites {
		if file := sourceFiles[site.Package][site.Location.File]; file != "" {
			site.Location.File = moduleSourcePath(root, file)
		}
		r.Obligations = append(r.Obligations, site)
	}
	return r, nil
}

func loadAuthorDeclarations(root string, pkg *packages.Package, names []string, dest []goDeclaration) error {
	sources := token.NewFileSet()
	for _, name := range pkg.CompiledGoFiles {
		file, err := parser.ParseFile(sources, name, nil, parser.SkipObjectResolution)
		if err != nil {
			return moduleError("package_load_error", err)
		}
		for _, item := range file.Decls {
			decl, ok := item.(*ast.FuncDecl)
			if !ok {
				continue
			}
			fn := decl.Name.Name
			if decl.Recv != nil {
				receiver := ast.Unparen(decl.Recv.List[0].Type)
				if star, ok := receiver.(*ast.StarExpr); ok {
					receiver = ast.Unparen(star.X)
				}
				switch n := receiver.(type) {
				case *ast.IndexExpr:
					receiver = n.X
				case *ast.IndexListExpr:
					receiver = n.X
				}
				n, ok := receiver.(*ast.Ident)
				if !ok {
					continue
				}
				fn = n.Name + "." + fn
			}
			i := slices.Index(names, fn)
			if i < 0 {
				continue
			}
			at := sources.PositionFor(decl.Name.Pos(), false)
			trimmed := *decl
			trimmed.Doc, trimmed.Body = nil, nil
			var source bytes.Buffer
			if err := format.Node(&source, sources, &trimmed); err != nil {
				return moduleError("declaration_unavailable", err)
			}
			dest[i] = goDeclaration{
				Function: fn, Declaration: source.String(),
				Location: core.Location{File: moduleSourcePath(root, at.Filename), Line: at.Line, Column: at.Column, Origin: "function"},
			}
		}
	}
	for i, declaration := range dest {
		if declaration.Declaration == "" {
			return moduleError("symbol_not_found", fmt.Errorf("%s: no declared function or method %q. Try vergo scan %s", pkg.PkgPath, names[i], pkg.PkgPath))
		}
	}
	return nil
}

func authorSourceFiles(pkg *packages.Package) map[string]map[string]string {
	files := make(map[string]map[string]string)
	packages.Visit([]*packages.Package{pkg}, func(p *packages.Package) bool {
		byBase := make(map[string]string)
		for _, file := range append(slices.Clone(p.GoFiles), p.CompiledGoFiles...) {
			byBase[filepath.Base(file)] = file
		}
		files[p.PkgPath] = byBase
		return true
	}, nil)
	return files
}

func moduleSourcePath(root, file string) string {
	relative, err := filepath.Rel(root, file)
	if err != nil {
		return filepath.ToSlash(file)
	}
	return filepath.ToSlash(relative)
}

func authorSourceError(root string, declarations []goDeclaration, err error) error {
	for _, d := range declarations {
		if rest, ok := strings.CutPrefix(err.Error(), filepath.Base(d.Location.File)+":"); ok {
			return fmt.Errorf("%s:%s", d.Location.File, rest)
		}
		if strings.Contains(err.Error(), "."+d.Function+":") || strings.Contains(err.Error(), ")."+d.Function[strings.LastIndex(d.Function, ".")+1:]+":") {
			return fmt.Errorf("%s:%d:%d: %w", d.Location.File, d.Location.Line, d.Location.Column, err)
		}
	}
	relative := strings.ReplaceAll(err.Error(), root+string(filepath.Separator), "")
	return errors.New(relative)
}

// Both renderers emit the root implementation after its nested callees.
func lastLeanDeclaration(model, name string) string {
	prefix := "def " + name
	for end := len(model); end > 0; {
		i := strings.LastIndex(model[:end], "\n"+prefix)
		if i < 0 {
			return ""
		}
		line, _, _ := strings.Cut(model[i+1:], "\n")
		if sig, _, _ := strings.Cut(line, " :="); strings.HasPrefix(sig, prefix+" ") || strings.HasPrefix(sig, prefix+":") {
			return sig
		}
		end = i
	}
	return ""
}

// Lean binder types are emitted by the model renderer. Bindings may group
// several Go parameters or contain a parenthesized BitVec element type.
var leanBinder = regexp.MustCompile(`\(([^():]+) : ([^()]*([(][^()]*[)][^()]*)?)\)`)

func authorDomain(p *core.Program, signature string, machine bool) []string {
	var out []string
	i := 0
	for _, m := range leanBinder.FindAllStringSubmatch(signature, -1) {
		for _, name := range strings.Fields(m[1]) {
			leanType := m[2]
			// A legacy scan can carry a padding slice before the numeric key.
			padding := i == 1 && leanType == "List Nat" && len(p.Inputs) == 2 && p.Inputs[i] == "uint64"
			if i >= len(p.Inputs) || padding {
				out = append(out, fmt.Sprintf("%s is a model-only parameter. Fix it when specifying the Go call.", name))
				continue
			}
			goType := p.Inputs[i]
			i++
			if machine {
				name = p.Function + " " + name
			}
			switch {
			case goType == "uint8" && leanType == "Nat":
				out = append(out, fmt.Sprintf("%s is a Go byte represented as Nat. Quantify over 0 through 255 (%s < 256).", name, strings.TrimPrefix(name, p.Function+" ")))
			case leanType == "Nat" && goType == "uint32":
				out = append(out, fmt.Sprintf("%s is a Go uint32 represented as Nat. Its upper bound is 2^32 exclusive.", name))
			case leanType == "Nat" && goType == "uint64":
				out = append(out, fmt.Sprintf("%s is a Go uint64 represented as Nat. Its upper bound is 2^64 exclusive.", name))
			case leanType == "Nat" && goType == "uint":
				out = append(out, fmt.Sprintf("%s is a Go uint represented as Nat. Its upper bound is 2^%d exclusive.", name, p.Bits))
			case goType == "int" && leanType == "Nat":
				out = append(out, fmt.Sprintf("%s is a Go int represented as Nat. Its modeled range is 0 ≤ n < 2^%d.", name, p.Bits-1))
			case goType == "int" && leanType == "Int":
				out = append(out, fmt.Sprintf("%s is a Go int represented as Int. Its range is -2^%d ≤ n < 2^%d.", name, p.Bits-1, p.Bits-1))
			case goType == "bool" && leanType == "Nat":
				out = append(out, fmt.Sprintf("%s is a Go bool represented as Nat, with 0 for false and 1 for true.", name))
			case goType == "[]uint64":
				out = append(out, fmt.Sprintf("%s represents a Go slice. Its length must fit a Go int.", name))
				if leanType == "List Nat" {
					out = append(out, fmt.Sprintf("Every element of %s must be less than 2^64.", name))
				}
			}
		}
	}
	if p.Writable {
		out = append(out, "The caller lends an exclusive writable slice window.")
	}
	return out
}

func (r authorReport) identity() string {
	if len(r.Machine) != 0 {
		return r.Package + ":" + strings.Join(r.Machine, ",")
	}
	return r.Package + ":" + r.Func
}

func (r authorReport) describe() string {
	var out strings.Builder
	if r.Name != "" {
		fmt.Fprintf(&out, "%s (%s)\n", r.Name, r.identity())
	} else {
		fmt.Fprintln(&out, r.identity())
	}
	fmt.Fprintf(&out, "Profile %s · Go int%d\n", r.Profile, r.IntBits)
	for _, d := range r.GoDeclarations {
		fmt.Fprintf(&out, "%s:%d:%d  %s\n", d.Location.File, d.Location.Line, d.Location.Column, d.Declaration)
		if d.LeanSignature != "" {
			fmt.Fprintln(&out, "  "+d.LeanSignature)
		}
	}
	fmt.Fprintln(&out, "Lean "+r.LeanSignature)
	for _, d := range r.DomainAssumptions {
		fmt.Fprintln(&out, "  "+d)
	}
	for _, k := range slices.Sorted(maps.Keys(r.ModelAssumptions)) {
		fmt.Fprintln(&out, "  "+r.ModelAssumptions[k])
	}
	if r.Contract != "" {
		fmt.Fprintln(&out, "Contract "+r.Contract)
	} else if r.Spec != "" {
		fmt.Fprintln(&out, "Built-in specification "+r.Spec)
	}
	if r.Proof != "" {
		fmt.Fprintln(&out, "Proof "+r.Proof)
	}
	for _, file := range r.HelperProofs {
		fmt.Fprintln(&out, "Helper proof "+file)
	}
	for _, file := range r.MissingFiles {
		fmt.Fprintln(&out, "Unavailable file "+file)
	}
	fmt.Fprintf(&out, "%d static proof sites\n", len(r.Obligations))
	for _, obligation := range r.Obligations {
		fmt.Fprintf(&out, "  %s:%d:%d  %s  %s\n", obligation.Location.File, obligation.Location.Line, obligation.Location.Column, obligation.ID, obligation.Goal)
	}
	return out.String()
}
