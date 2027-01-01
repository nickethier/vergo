// Command vergo extracts and checks a supported Go function.
package main

import (
	"crypto/sha256"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"slices"
	"strings"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/evidence"
	"github.com/nickethier/vergo/internal/gotarget"
	"github.com/nickethier/vergo/pkg/shared/quint"
)

const usage = `vergo <extract|emit|obligations|validate|check|witness> -pkg . (-func NAME | -machine METHODS)
  -coverage  generate a return-coverage goal for auto check or obligations
  -machine State.Reserve,State.Commit  select methods instead of -func (auto)
  -func NAME, NAME[T,...] or Type.Method  select a package function or supported method
  -profile scalar (default), auto, byte-loop, scan, slice-index, lower-bound, ordered, move, sequence or mutable
  -spec equal|index|contains|min|max  select a scan contract (slice-index implies index)
  -spec less|compare|sorted|lex|binary|add64  select an ordered profile target
  -spec reverse|reverse-range|break-patterns|insertion|partial-insertion|partition-equal|partition|sift-down|heap-sort|pdqsort|sort  select a mutable slice contract
                         insertion, partial-insertion, partition-equal, partition, sift-down, heap-sort, pdqsort and sort also exist with -by-key, for slices.SortFunc
  -spec swap-range|rotate|insertion-stable-by-key|sym-merge-by-key|stable-by-key|sort-stable-by-key  select a mutable contract for slices.SortStableFunc
  -helper-proof FILE or SPEC=FILE  positional in callee order, or named once per helper contract
  extract   write validated IR JSON
  emit      write Lean source (optionally with -contract FILE -proof FILE)
  obligations  export generated modules and source-linked proof guidance
  validate  prove model agreement with the quoted IR
  check     check a contract using -proof FILE with Lean
  witness   check a refutation with -contract FILE -input 100,90,18446744073709551615`

func digest(b []byte) string { return fmt.Sprintf("%x", sha256.Sum256(b)) }
func main() {
	if len(os.Args) == 1 {
		fmt.Println(everydayHelp)
		return
	}
	err := quint.ExportBundled()
	if err == nil {
		err = run(os.Args[1:], os.Stdout)
	}
	if err != nil {
		var f *moduleFailure
		// The text of verify and status already ends with this count.
		counted := errors.As(err, &f) && (f.Code == "verification_failed" || f.Code == "evidence_incomplete")
		if !counted || slices.Contains(os.Args, "--json") {
			fmt.Fprintln(os.Stderr, err)
		}
		if (os.Args[1] == "conform" || os.Args[1] == "replay" || os.Args[1] == "shrink" || os.Args[1] == "hunt" || os.Args[1] == "temporal" || os.Args[1] == "regress" || os.Args[1] == "inspect") && !errors.Is(err, errDivergence) {
			os.Exit(2)
		}
		os.Exit(1)
	}
}

type request struct {
	platform                          gotarget.Platform
	action, profile, pkg, fn, machine string
	spec, contract, proof, input      string
	helpers                           []string
	coverage                          bool
}

func (a *request) parse(args []string) error {
	a.helpers = nil
	if len(args) == 0 {
		return errors.New(usage)
	}
	a.action = args[0]
	if !slices.Contains(engineCommands, a.action) {
		return errors.New(usage)
	}
	seeHelp := fmt.Sprintf("Run vergo help %s for its options.", a.action)
	f := flag.NewFlagSet(a.action, flag.ContinueOnError)
	f.SetOutput(io.Discard)
	f.StringVar(&a.profile, "profile", "scalar", "scalar, auto, byte-loop, scan, slice-index, lower-bound, ordered, move, sequence or mutable")
	f.BoolVar(&a.coverage, "coverage", false, "generate a return-coverage goal")
	f.StringVar(&a.pkg, "pkg", ".", "one package")
	f.StringVar(&a.machine, "machine", "", "comma-separated value methods on one state type")
	f.StringVar(&a.fn, "func", "", "Go function")
	f.StringVar(&a.contract, "contract", "", "Lean contract module (.lean) or legacy JSON")
	f.StringVar(&a.proof, "proof", "", "Lean module or tactic body")
	f.StringVar(&a.spec, "spec", "", "built-in contract")
	f.Func("helper-proof", "callee proof module or tactic body (repeatable)", func(path string) error {
		if path == "" {
			return errors.New("empty helper proof path")
		}
		a.helpers = append(a.helpers, path)
		return nil
	})
	f.StringVar(&a.input, "input", "", "witness input vector")
	if err := f.Parse(args[1:]); err != nil {
		return fmt.Errorf("%w. %s", err, seeHelp)
	}
	supplied := map[string]bool{}
	f.Visit(func(fl *flag.Flag) { supplied[fl.Name] = true })
	if supplied["machine"] {
		if supplied["func"] || supplied["profile"] && a.profile != "auto" {
			return errors.New("-machine replaces -func and requires auto")
		}
		a.profile = "auto"
		seen := map[string]bool{}
		for _, method := range strings.Split(a.machine, ",") {
			receiver, name, ok := strings.Cut(method, ".")
			if !ok || receiver == "" || name == "" || seen[method] {
				return errors.New("-machine requires distinct Type.Method names")
			}
			seen[method] = true
		}
	}
	switch {
	case f.NArg() != 0:
		return fmt.Errorf("unexpected argument %q. %s", f.Arg(0), seeHelp)
	case a.pkg == "" || strings.HasPrefix(a.pkg, "-") || strings.Contains(a.pkg, "="):
		return fmt.Errorf("-pkg needs one package, got %q. %s", a.pkg, seeHelp)
	case a.fn == "" && a.machine == "":
		return fmt.Errorf("%s needs -func NAME or -machine METHODS. %s", a.action, seeHelp)
	}
	if a.coverage && ((a.action != "check" && a.action != "obligations") || a.profile != "auto" || a.machine != "" || a.contract == "") {
		return errors.New("-coverage requires check or obligations with -profile auto -func and -contract")
	}
	if a.input != "" && a.action != "witness" {
		return errors.New("-input requires witness")
	}
	if a.action == "witness" && (a.profile != "scalar" || a.proof != "") {
		return errors.New("witness requires scalar and no proof")
	}
	if a.action == "obligations" && (a.proof != "" || len(a.helpers) != 0) {
		return errors.New("obligations requires no proof files")
	}
	if (a.action == "validate" || a.action == "extract") && (len(a.helpers) != 0 || a.contract != "" || a.proof != "") {
		return errors.New("validate and extract use no contract or proof files")
	}
	if a.action == "check" && a.proof == "" {
		return errors.New("check requires -proof")
	}
	if a.spec != "" && a.profile != "ordered" && a.profile != "scan" && a.profile != "mutable" {
		return errors.New("-spec requires ordered, scan or mutable")
	}
	if a.contract != "" && a.profile != "scalar" && a.profile != "byte-loop" && a.profile != "auto" {
		return errors.New("-contract requires scalar, byte-loop or auto")
	}
	switch a.profile {
	case "scalar", "byte-loop", "auto":
		if a.profile == "auto" && a.contract != "" && !strings.HasSuffix(a.contract, ".lean") {
			return errors.New("auto requires a Lean contract module")
		}
		if len(a.helpers) != 0 {
			return errors.New("unused helper proof")
		}
		if a.contract == "" && (a.proof != "" || a.action == "witness") {
			return errors.New("supply -contract")
		}
	case "ordered":
		if a.spec == "" {
			return errors.New("ordered requires -spec")
		}
	case "mutable":
		switch a.spec {
		case "insertion", "partial-insertion", "partition-equal", "partition", "sift-down", "heap-sort", "pdqsort", "sort",
			"insertion-by-key", "partial-insertion-by-key", "partition-equal-by-key", "partition-by-key", "sift-down-by-key", "heap-sort-by-key", "pdqsort-by-key", "sort-by-key",
			"rotate", "insertion-stable-by-key", "sym-merge-by-key", "stable-by-key", "sort-stable-by-key":
		case "reverse", "reverse-range", "break-patterns", "swap-range":
			if len(a.helpers) != 0 {
				return errors.New("unused helper proof")
			}
		default:
			return errors.New("mutable requires -spec reverse, reverse-range, break-patterns, insertion, partial-insertion, partition-equal, partition, sift-down, heap-sort, pdqsort, sort or a contract for slices.SortStableFunc")
		}
	case "scan":
		if a.spec != "" && (a.action == "extract" || a.action == "validate") {
			return errors.New("scan -spec requires check, emit or obligations")
		}
		if a.spec == "" && (a.proof != "" || len(a.helpers) != 0) {
			return errors.New("scan proof requires -spec")
		}
	case "slice-index":
		if a.action == "check" || a.action == "emit" || a.action == "obligations" {
			a.spec = "index"
		}
	case "lower-bound", "move", "sequence":
	default:
		return fmt.Errorf("unknown -profile %q. %s", a.profile, seeHelp)
	}
	return nil
}

// The audit checks a proposition about the generated model. It cannot
// promote a conditional theorem to coverage of all Go executions.
const modelScope = "model"

func run(args []string, w io.Writer) error {
	if len(args) == 0 {
		return runHelp(nil, w)
	}
	switch args[0] {
	case "help", "-h", "-help", "--help":
		return runHelp(args[1:], w)
	case "model":
		return runModel(args[1:], w)
	}
	if args[0] == "--version" {
		return runModule("version", args[1:], w)
	}
	if len(args) > 1 && args[1] == "--contracts" && (args[0] == "try" || args[0] == "verify" || args[0] == "status") {
		return runContracts(args[0], args[2:], w)
	}
	if moduleHelp[args[0]] != "" {
		return runModule(args[0], args[1:], w)
	}
	if !slices.Contains(engineCommands, args[0]) {
		return unknownCommand(args, w)
	}
	if slices.ContainsFunc(args[1:], asksForHelp) {
		return runHelp(args[:1], w)
	}
	var a request
	if err := a.parse(args); err != nil {
		return err
	}
	return a.execute(w, nil)
}

// A replay stops after generating the check inputs. It never runs proof
// modules or emits a successful proof result.
func (a request) execute(w io.Writer, replay func(map[string]any) error) error {
	enc := json.NewEncoder(w)
	enc.SetIndent("", "  ")
	r := map[string]any{"status": "unknown", "action": a.action, "profile": a.profile}
	names := []string{a.fn}
	if a.machine != "" {
		names = strings.Split(a.machine, ",")
		r["methods"] = names
	} else {
		r["function"] = a.fn
	}
	fail := func(err error) error {
		r["error"] = err.Error()
		if e := enc.Encode(r); e != nil {
			return e
		}
		return err
	}
	dir, err := os.Getwd()
	if err != nil {
		return fail(err)
	}
	checking := a.action == "obligations" || a.action == "check" || a.action == "witness" || a.action == "validate"
	var manifest evidence.Manifest
	if checking {
		manifest, err = evidence.CollectFor(dir, a.pkg, a.platform)
		if err != nil {
			return fail(err)
		}
		r["build"] = manifest
	}
	roots, err := core.LoadRootsFor(dir, a.pkg, names, a.platform)
	if err != nil {
		r["status"] = "unsupported"
		return fail(err)
	}
	if err := core.OnlyForRules(roots); err != nil && a.action != "extract" {
		r["status"] = "unsupported"
		return fail(err)
	}
	p := roots[0]
	if checking && !slices.Equal(manifest.Targets, []string{p.Package}) {
		return fail(errors.New("source manifest and frontend package disagree"))
	}
	kind, err := contractKind(a.profile, a.spec, p)
	if err != nil {
		r["status"] = "unsupported"
		return fail(err)
	}
	model, interfaces, err := renderInterfaces(roots, kind, a.machine != "")
	if err != nil {
		r["status"] = "unsupported"
		return fail(err)
	}
	children, err := helpersFor(kind, p, manifest, checking)
	if err != nil {
		return fail(err)
	}
	if a.action == "extract" {
		if a.machine != "" {
			return enc.Encode(roots)
		}
		if a.profile != "ordered" {
			return enc.Encode(p)
		}
		bundle := map[string]any{"spec": kind, "program": p}
		if len(children) != 0 {
			bundle["callee"] = children[0].p
		}
		return enc.Encode(bundle)
	}
	r["package"], r["int_bits"], r["ir_version"] = p.Package, p.Bits, p.Version
	if a.machine != "" {
		err = recordMachine(r, roots, model)
	} else {
		err = recordModel(r, "", p, model)
	}
	if err != nil {
		return fail(err)
	}
	assumptions := core.ModelAssumptions(roots)
	if len(assumptions) > 0 {
		r["model_assumptions"] = assumptions
	}
	r["transition_sha256"] = r["ir_sha256"]
	var namespaces []string
	for i, child := range children {
		body, err := helperModel(model, child.ns)
		if err != nil {
			return fail(err)
		}
		if err := recordModel(r, helperKey(i), child.p, body); err != nil {
			return fail(err)
		}
		namespaces = append(namespaces, child.ns)
		r[strings.TrimSuffix(helperKey(i), "_")] = child.name
	}
	if a.profile == "ordered" || a.spec != "" {
		r["spec"] = kind
	}
	agreements := a.rootAgreements(roots)
	ms, err := a.bind(p, model, kind, children, r, agreements)
	if err != nil {
		return fail(err)
	}
	var coverageApplication string
	if a.coverage {
		coverage, err := returnCoverage(interfaces.Functions[0], model)
		if err != nil {
			r["status"] = "unsupported"
			return fail(err)
		}
		r["return_coverage"] = coverage
		coverageApplication = coverage.Application
		ms = slices.Insert(ms, 1, check.Module{Name: "Coverage", Source: "import Model\n\n" + coverage.Proposition + "\n"})
		for i := range ms {
			switch ms[i].Name {
			case "Contract":
				ms[i].Source = "import Coverage\n" + ms[i].Source + "\ndef Contract.Contract : Prop := " + coverageApplication + "\n"
			case "Audit":
				// Check the generated proposition independently of the author's namespace.
				ms[i] = auditModuleFor(true, coverageApplication, namespaces, agreements...)
			}
		}
	}
	if a.action == "emit" {
		_, err = io.WriteString(w, flatten(ms))
		return err
	}
	r["claim_scope"] = modelScope
	r["render_interfaces"] = interfaces
	r["source_lean_sha256"] = digest([]byte(flatten(ms)))
	hashes := map[string]string{}
	for _, m := range ms {
		hashes[m.Name] = digest([]byte(m.Source))
	}
	r["module_sha256"] = hashes
	if a.action == "check" || a.action == "obligations" {
		ir, _ := r["ir_sha256"].(string)
		planDigest, err := renderingDigest(interfaces, assumptions, ir, hashes["Model"])
		if err != nil {
			return fail(err)
		}
		r["render_interfaces_sha256"] = planDigest
		if a.machine != "" {
			r["obligations"] = core.MachineObligations(roots)
		} else {
			r["obligations"] = core.Obligations(p)
		}
	}
	if a.action == "obligations" {
		if _, ok := hashes["Contract"]; !ok {
			return fail(errors.New("obligations requires a contract or specification"))
		}
		modules := make(map[string]string)
		for _, m := range ms {
			modules[m.Name] = m.Source
		}
		audit := auditModuleFor(true, coverageApplication, namespaces, agreements...)
		modules[audit.Name] = audit.Source
		hashes[audit.Name] = digest([]byte(audit.Source))
		r["modules"] = modules
	} else if replay == nil {
		// Only an authored contract can be empty by mistake. Built-in
		// specifications and legacy JSON contracts always name the code.
		inspect := a.action == "check" && strings.HasSuffix(a.contract, ".lean") && !a.coverage
		version, out, rule, err := check.RunModulesFor(ms, a.platform, inspect)
		if rule != "" {
			r["rule_check"] = rule
		}
		r["lean"], r["diagnostics"] = version, out
		if err != nil {
			found := check.Diagnostics(out)
			authored := map[string]string{"Proof": a.proof, "Contract": a.contract}
			if paths, e := helperProofPaths(a.helpers, children); e == nil {
				for i, path := range paths {
					authored[helperModuleName(i)] = path
				}
			}
			locate(found, ms, authored)
			r["lean_diagnostics"] = found
			return fail(err)
		}
	}
	after, err := evidence.CollectFor(dir, a.pkg, a.platform)
	if err != nil {
		return fail(err)
	}
	if after.Digest != manifest.Digest {
		return fail(errors.New("build inputs changed during verification"))
	}
	type inputFile struct{ path, key string }
	files := []inputFile{{a.contract, "contract_sha256"}, {a.proof, "proof_sha256"}}
	paths, err := helperProofPaths(a.helpers, children)
	if err != nil {
		return fail(err)
	}
	for i, path := range paths {
		files = append(files, inputFile{path, helperKey(i) + "proof_sha256"})
	}
	for _, file := range files {
		path, sum := file.path, r[file.key]
		if path == "" {
			continue
		}
		data, e := os.ReadFile(path)
		if e != nil || digest(data) != sum {
			return fail(errors.New("contract or proof changed during verification"))
		}
	}
	if a.action == "obligations" {
		r["status"] = "obligations_generated"
		return enc.Encode(r)
	}
	r["translation"] = a.translation()
	if replay != nil {
		delete(r, "status")
		return replay(r)
	}
	r["status"] = "model_proved"
	if a.coverage {
		r["claim_scope"] = "model_return_coverage"
	}
	if a.action == "validate" {
		r["status"] = "translation_validated"
	}
	if a.action == "witness" {
		r["status"] = "model_refuted"
	}
	return enc.Encode(r)
}

func (a request) translation() string {
	switch a.profile {
	case "auto":
		return "ir_model_agreement"
	case "ordered":
		return "ordered_ir_model_agreement"
	case "move", "sequence":
		return "record_ir_model_agreement"
	case "mutable":
		return "mutable_ir_model_agreement"
	case "byte-loop":
		return "byte_ir_model_agreement"
	case "scalar":
		return "scalar_ir_model_agreement"
	default:
		return "slice_ir_model_agreement"
	}
}
