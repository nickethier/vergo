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
	"slices"
	"strings"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/evidence"
	"github.com/nickethier/vergo/internal/manifest"
	"github.com/nickethier/vergo/internal/selector"
	"golang.org/x/tools/go/packages"
)

type authorReport struct {
	FailedStage string `json:"failed_stage,omitempty"`
	manifest.Target
	IntBits           int                `json:"int_bits"`
	GoDeclarations    []goDeclaration    `json:"go_declarations"`
	LeanSignature     string             `json:"lean_signature"`
	RenderInterfaces  renderedInterfaces `json:"render_interfaces"`
	DomainAssumptions []string           `json:"domain_assumptions"`
	ModelAssumptions  map[string]string  `json:"model_assumptions"`
	Obligations       []core.Obligation  `json:"obligations"`
	MissingFiles      []string           `json:"missing_files,omitempty"`
	Created           []string           `json:"created,omitempty"`
}

type goDeclaration struct {
	core.Selection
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
		for _, rule := range assumptionLines(r.DomainAssumptions, r.ModelAssumptions) {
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
		if !isLeanEngine(a.target.Engine) {
			return inspectModule(root, []string{a.selector}, explainRecorded)
		}
	}
	r, err := inspectAuthor(root, a.target, nil)
	if err != nil && r != nil {
		var out strings.Builder
		for _, d := range r.GoDeclarations {
			writeSelection(&out, r.Package, d.Selection)
		}
		fmt.Fprintln(&out, "Failed stage", r.FailedStage)
		return r, out.String(), err
	}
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
	r := &authorReport{Target: t, FailedStage: "load", DomainAssumptions: []string{}, Obligations: []core.Obligation{}}
	// Load cheap file metadata for declaration text and source paths. Core
	// builds the typed SSA graph separately to confirm the model can render.
	ps, err := packages.Load(&packages.Config{
		Dir: root, Mode: packages.NeedName | packages.NeedFiles | packages.NeedCompiledGoFiles | packages.NeedImports | packages.NeedDeps,
		Env: append(os.Environ(), "GOPACKAGESDRIVER=off"),
	}, t.Package)
	if err != nil {
		return r, moduleError("package_load_error", err)
	}
	if len(ps) != 1 || ps[0].PkgPath == "" {
		return r, moduleError("package_load_error", fmt.Errorf("%q: expected one Go package. Try vergo scan", t.Package))
	}
	pkg := ps[0]
	if len(pkg.Errors) > 0 {
		return r, moduleError("package_load_error", authorSourceError(root, nil, pkg.Errors[0]))
	}
	t.Package = pkg.PkgPath
	r.Package = t.Package
	r.GoDeclarations = make([]goDeclaration, len(names))
	r.FailedStage = "declaration"
	if err := loadAuthorDeclarations(root, pkg, names, r.GoDeclarations); err != nil {
		return r, err
	}
	roots, stage, err := core.InspectRoots(root, t.Package, names)
	r.FailedStage = stage
	if err != nil {
		code := "unsupported_target"
		if stage == "load" {
			code = "package_load_error"
		}
		return r, moduleError(code, authorSourceError(root, r.GoDeclarations, err))
	}
	for i, root := range roots {
		r.GoDeclarations[i].RecordOrigins(root)
	}
	r.FailedStage = "rendering"
	if err := core.OnlyForRules(roots); err != nil && dir != nil {
		return r, moduleError("unsupported_target", err)
	}
	p := roots[0]
	r.IntBits, r.ModelAssumptions = p.Bits, core.ModelAssumptions(roots)
	kind, err := contractKind(t.Profile, t.Spec, p)
	if err != nil {
		return r, moduleError("unsupported_target", err)
	}
	_, interfaces, err := renderInterfaces(roots, kind, len(t.Machine) != 0)
	if err != nil {
		return r, moduleError("unsupported_target", authorSourceError(root, r.GoDeclarations, err))
	}

	r.FailedStage = ""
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

	r.RenderInterfaces = interfaces
	sites := core.Obligations(p)
	if interfaces.Dispatch != nil {
		sites = core.MachineObligations(roots)
		r.LeanSignature = qualifyLeanDeclaration(interfaces.Dispatch.Declaration, "Machine.")
	}
	for i, boundary := range interfaces.Functions {
		function := ""
		if interfaces.Dispatch == nil {
			r.LeanSignature = boundary.Declaration
		} else {
			function = roots[i].Function
			ns := core.TransitionNamespace(roots[i])
			r.GoDeclarations[i].LeanSignature = qualifyLeanDeclaration(boundary.Declaration, "Machine."+ns+".")
		}
		r.DomainAssumptions = append(r.DomainAssumptions, authorDomain(boundary, function)...)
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
			i := slices.IndexFunc(names, func(name string) bool { return selector.Base(name) == fn })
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
				Selection: core.DescribeSelection(names[i], decl.Type.TypeParams.NumFields()),
				Function:  names[i], Declaration: source.String(),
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

func qualifyLeanDeclaration(declaration, namespace string) string {
	return "def " + namespace + strings.TrimPrefix(declaration, "def ")
}

func guardScope(boundary core.RenderInterface) string {
	if !boundary.MayReject {
		return ""
	}
	return boundary.Function + " has a partial model. A representation guard can exclude a Go return. Neither invalid nor none alone proves a panic. See render_interfaces guards, including callees, and prove coverage separately."
}

func authorDomain(boundary core.RenderInterface, function string) []string {
	var out []string
	if note := guardScope(boundary); note != "" {
		out = append(out, note)
	}
	for _, rule := range boundary.BoundaryDomain().Assumptions() {
		out = append(out, rule)
	}
	if note := boundary.UnknownCallsNote(); note != "" {
		out = append(out, note)
	}
	if boundary.WritableReceiver && len(boundary.Results) > 1 {
		out = append(out, "The model returns the Go results in declaration order followed by the final receiver. The first input is the original receiver.")
	}
	for _, binder := range boundary.Binders {
		value := binder.Value
		name := binder.Name
		if binder.Padding && boundary.Adapter == "fuel-step" && binder.Name == "fuel" {
			if slices.ContainsFunc(boundary.Callees, func(c core.RenderInterface) bool { return c.Adapter == "fuel-step" }) {
				out = append(out, "fuel counts loop header visits, including the final exit check. Every call to a function with a loop starts with the same fuel again. Exhaustion says nothing about termination. Prove a sufficient budget.")
				continue
			}
			out = append(out, "fuel counts loop header visits, including the final exit check. Exhaustion says nothing about termination. Prove a sufficient budget, then use implementation_stable for larger budgets.")
			continue
		}
		if binder.Padding && boundary.Adapter == "storage" && name == "grow" {
			out = append(out, "Quantify over admissible grow policies for a portable result. A fixed policy restricts the claim.")
			continue
		}
		if binder.Padding {
			out = append(out, fmt.Sprintf("%s is a model-only parameter. Fix it when specifying the Go call.", name))
			continue
		}
		if function != "" {
			name = function + " " + name
		}
		switch {
		case value.GoType == "uint8" && value.LeanType == "Nat":
			out = append(out, fmt.Sprintf("%s is a Go byte represented as Nat. Quantify over 0 through 255 (%s < 256).", name, binder.Name))
		case value.GoType == "bool" && value.LeanType == "Nat":
			out = append(out, fmt.Sprintf("%s is a Go bool represented as Nat, with 0 for false and 1 for true.", name))
		case value.GoType == "string":
			out = append(out, fmt.Sprintf("%s is an immutable sequence of bytes. Its length is at most %s. Invalid UTF-8 is allowed.", name, value.Max))
		case value.Element != nil && !strings.HasPrefix(value.GoType, "[]"):
			out = append(out, fmt.Sprintf("%s is a Go array passed by value with exactly %s elements of type %s. Updating a copy leaves the original unchanged.", name, value.Max, value.Element.GoType))
		case value.Element != nil:
			out = append(out, fmt.Sprintf("%s represents a Go slice. Its length must fit a Go int (at most %s).", name, value.Max))
			if value.Element.LeanType == "Nat" && value.Element.Max != "" {
				out = append(out, fmt.Sprintf("Every element of %s must be at most %s.", name, value.Element.Max))
			}
		case value.Min != "" && value.Max != "" && (value.LeanType == "Int" || value.LeanType == "Nat"):
			out = append(out, fmt.Sprintf("%s is a Go %s represented as %s. Its modeled range is %s ≤ %s ≤ %s.", name, value.GoType, value.LeanType, value.Min, binder.Name, value.Max))
		}
	}
	return out
}

func (r authorReport) identity() string {
	if len(r.Machine) != 0 {
		return r.Package + ":" + strings.Join(r.Machine, ",")
	}
	return r.Package + ":" + r.Func
}

// Use one deterministic presentation of the JSON rules across authoring,
// generated contract comments and verification summaries.
func assumptionLines(domain []string, model map[string]string) []string {
	lines := slices.Clone(domain)
	for _, k := range slices.Sorted(maps.Keys(model)) {
		if rule := model[k]; !slices.Contains(domain, rule) {
			lines = append(lines, rule)
		}
	}
	return lines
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
		writeSelection(&out, r.Package, d.Selection)
		if d.LeanSignature != "" {
			fmt.Fprintln(&out, "  "+d.LeanSignature)
		}
	}
	fmt.Fprintln(&out, "Lean "+r.LeanSignature)
	for _, rule := range assumptionLines(r.DomainAssumptions, r.ModelAssumptions) {
		fmt.Fprintln(&out, "  "+rule)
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
