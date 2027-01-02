package main

import (
	"context"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"time"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/manifest"
	"github.com/nickethier/vergo/pkg/shared/quint"
)

var moduleHelp = map[string]string{
	"prove":    proveHelp,
	"inspect":  "vergo inspect -target ID -test NAME [--json]\nRuns trusted Go code. Select one manifest test that calls mbt.Run directly. Stops that mbt.Run before replay or generation. Other test code still runs. Reports settings and linked Quint differences without issuing receipts. Use plan for static inspection.",
	"connect":  "vergo connect -spec FILE -invariant NAME [-module M] [-dir DIR] [-omit a,b] [--json]\nWrite the Go test that connects a Quint model to your code, with one function to fill in for each action of the model, and add both checks to vergo.yaml. Paths are relative to the module root. The test goes beside the nearest Go code above the model unless -dir names another directory. -omit names variables that only the model needs, and the test then does not compare them. Tries random runs of the model first, and writes nothing if they break its invariant. Overwrites nothing.\n\nThe test tries only steps that the model allows. If reserve needs n <= free, no run reserves more, so nobody checks that your code refuses it. Add an action for the refusal, which leaves the state as it is:\n\n  action reserveRefused(n) = all { n > free, free' = free }\n\nIn its handler, call your code and return an error if the code accepts the request.",
	"temporal": "vergo temporal -spec FILE -property NAME [-module M] [-init init] [-step step] [-timeout 2m] [--json]\nExperimental diagnostic for finite models. No verification receipt.",
	"regress":  "vergo regress add -target ID [-test NAME] -expect itf FILE [--json]\nvergo regress list|check -target ID [-test NAME] [--json]\nvergo regress update -target ID [-test NAME] [--json]\nRuns a trusted MBT test. Review the expected ITF states before adding a passing case to its RegressionsDir.\nSaved cases belong to one version of the model. After you change the model, update computes them again with the same actions and inputs, and keeps the result if the code passes. It changes nothing if the model no longer allows one of them.",

	"doctor":  "vergo doctor [-require-lean] [--json]\nInspect Go, Lean 4.22.0, the workspace and module root. Outside a module it checks only the tools. Also shows whether Quint 0.35, goint 0.4.0 and Java 21 are there. They and Lean are optional, because only a part of Vergo needs each of them. Exits 1 if Go or the module does not work, and with -require-lean also if Lean does not.",
	"setup":   "vergo setup [-yes] [-quint] [-lean=false] [-library=false | -all-libraries] [-guide=false] [--json]\nInstall Lean 4.22.0 for Vergo and write a skill for coding agents into the module, in .agents/skills/vergo with a link in .claude/skills. Adds a short section to an existing AGENTS.md or CLAUDE.md, or creates AGENTS.md if there is neither. Shows the plan and asks first. Does nothing without -yes if it cannot ask.\nLean goes to .vergo in your home directory, or to $VERGO_HOME. Only Vergo uses it: an existing Lean, elan and PATH stay as they are. Nothing is downloaded if Lean 4.22.0 already works.\nBy default Lean builds common loop support and parts inferred from this module's rules. Other parts build on demand. Use -all-libraries to cache every proof library variant for CI, or -library=false to defer all builds.\n-quint also installs Quint 0.35.0 there, for testing Go code against a model. It also installs goint 0.4.0, which checks every run of a model up to a bound. They need neither Node nor Java. Vergo prefers a quint on PATH to its own copy. An existing Quint and ~/.quint stay as they are.\n-lean=false or -guide=false leaves out that part.",
	"init":    "vergo init [--json]\nCreate vergo.yaml in the module root without overwriting files.",
	"scan":    "vergo scan [./... | ./pkg:Func[Type]] [--all] [--all-blockers] [--generated] [--json]\nFind the functions most worth a rule and suggest a Go rule for each. If few of them have a model, also suggests rules that only vergo try can test. Summarizes what blocks the others. Needs no Lean and does not run your code.\nWith --all, also list every function with its first blocker. With --all-blockers and one function, list everything that blocks it, in its own code and in what it calls. That takes seconds. For a package, the lists are quick estimates. Functions in generated files are only counted, unless you add --generated or name one. --json always reports every function, without suggestions.",
	"rules":   "vergo rules [-run REGEXP] [--all-blockers] [./...] [--json]\nList functions named RuleXxx in _test.go files. A rule takes the inputs to cover and returns a single bool. Reports whether Vergo can model each one. Does not run Lean or prove anything.\nA blocked rule shows the first thing that Vergo cannot model. With --all-blockers, list everything that blocks it, which can take up to half a minute for each blocked rule. Exits 1 if a RuleXxx function has another signature.",
	"try":     "vergo try [-run REGEXP] [-n 10000] [-time 5s] [-seed 42] [-save] [./...] [--json]\nCall each Go rule with edge cases and random inputs, up to -n inputs or -time per rule. Prints a simplified failing input. A rule is barely tested if fewer than 100 inputs, and at most a tenth, got past its early return true. -save writes a failing input as a Go test next to the rule, with a small type for each interface that Vergo made up. Inputs can be Protobuf messages. Runs trusted Go code, but no tests and no TestMain. Needs no Lean. Exits 1 if a rule is broken or could not be tried.",
	"add":     "vergo add ./pkg:Func --name ID [--contract EXISTING] [--proof EXISTING] [--json]\nSelect a function or Type.Method. Use vergo add . --machine Type.A,Type.B --name ID for a group. Advanced options include --profile, --spec and repeatable --helper-proof.",
	"explain": "vergo explain ID|./pkg:Func [--json]\nInspect a Lean signature or a Quint or Go test plan and recorded evidence. No checks rerun. Use status for a pass/fail gate.",
	"conform": "vergo conform -target ID -heap FILE [--json]\nvergo conform -target ID [-samples 1000] [-seed 42] [-fuzz 30s] [-domain FILE] [-oracle FILE | -admit FILE] [--json]\nvergo conform -target ID -traces N [-depth 20] [-seed 42] [-oracle FILE] [--json]\nExecute trusted Go and Lean code on every declared platform. Exit 1 for divergence, 2 for incomplete runs.",
	"plan":    "vergo plan [ID ...] [--json]\nShow resolved settings without executing tests or proofs.",
	"shrink":  "vergo shrink -target ID [-test NAME] [-budget 256] FILE.itf.json [--json]\nFind fewer steps that make a trusted MBT test fail in the same way: after the same action, and in the same variables or with the same error. Leaves steps out and also tries new random runs, up to -budget (at most 1024). Takes ten seconds to a minute. Writes a new file under .vergo/failures.",
	"hunt":    "vergo hunt -target ID [-test NAME] [-time 10m] [-steps N] [-seed N] [--json]\nSearch for bugs for longer than vergo verify does. Runs trusted Go code against new random runs of its model until one fails or the time is over, then looks for fewer steps that fail in the same way. Some runs have two or four times as many steps as in the test, unless -steps sets the most. Also finds code that hangs or ends the test process. The first failure is saved under .vergo/failures. Stores no receipts, so vergo verify still has to check the target. Exits 1 if a run failed.\nThe same -seed leads to the same runs.",
	"replay":  "vergo replay -target ID [-test NAME] [-shrink [-budget 256]] FILE.itf.json [--json]\nRun the selected manifest test against one Quint trace. This does not issue verification receipts.\nvergo replay [-allow-drift | -shrink [-budget 32] [-admit FILE]] FILE [--json]\nReplay saved cases against a trusted manifest target. Require matching build, model and contract unless -allow-drift is set. Heap artifacts require exact fingerprints and do not support shrinking.",
	"export":  "vergo export -expect go|lean -out PATH_test.go FILE [--json]\nReplay a trusted differential failure twice and create a new test in its target package.",
	"verify":  "vergo verify [ID ...] [--json [--full]]\nRun all selected checks. Lean files are executable. Only run trusted code or use an isolated environment.\n--json reports each outcome, its first errors and the command to rerun. --full adds the inputs and report that the receipt records.\n\nvergo verify [-run REGEXP] [-timeout 2m] [-assumptions] ./... [--json]\nWith a package pattern or -run, prove the functions named RuleXxx in _test.go files instead. Each rule is proved, broken (a failing input is shown), unproved, or blocked if Vergo cannot model it. Prints each result when it is ready, and what is still running to standard error. -timeout limits the time that Lean spends on each rule. After the results, it says what the proofs assume. One line covers all structs with fields that the code never reads, and -assumptions prints them in full. Exits 1 unless every selected rule is proved. Uses the active Go platform and stores no receipts.",
	"status":  "vergo status [ID ...] [--json [--full]]\nCheck the freshness of stored results. Run vergo verify to refresh them.",
	"version": "vergo version [--json]\nShow the Vergo version, the Go version that built it and the platform. A binary built with an older Go release may fail to load code for a newer one.",
}

type moduleFailure struct {
	Code    string `json:"code"`
	Message string `json:"message"`
}

func (e *moduleFailure) Error() string         { return e.Message }
func moduleError(code string, err error) error { return &moduleFailure{code, err.Error()} }

type moduleResponse struct {
	Version int            `json:"version"`
	Command string         `json:"command"`
	Status  string         `json:"status"`
	Result  any            `json:"result,omitempty"`
	Error   *moduleFailure `json:"error,omitempty"`
}

func runModule(cmd string, args []string, w io.Writer) error {
	jsonFlag := func(s string) bool {
		return s == "--json" || (cmd == "conform" || cmd == "replay" || cmd == "export") && s == "-json"
	}
	asJSON := slices.ContainsFunc(args, jsonFlag)
	args = slices.DeleteFunc(slices.Clone(args), jsonFlag)
	var result any
	var human string
	var err error
	if slices.ContainsFunc(args, asksForHelp) {
		human = moduleHelp[cmd]
		result = map[string]string{"help": human}
	} else if cmd == "prove" && asJSON && len(args) > 0 && args[0] == "-watch" {
		return watchScalar(args[1:], os.Stdin, w)
	} else if cmd == "version" {
		result, human, err = versionModule(args)
	} else if cmd == "setup" {
		result, human, err = setupModule(args, asJSON)
	} else {
		if cmd == "scan" && asJSON {
			args = append(args, "--json") // it has text that is slow to prepare
		}
		live := w
		if asJSON {
			live = nil
		}
		result, human, err = dispatchModule(cmd, args, live)
		err = explainLoadFailure(err)
	}
	if asJSON {
		response := moduleResponse{Version: 1, Command: cmd, Status: "ok", Result: result}
		if err != nil {
			response.Status = "error"
			if !errors.As(err, &response.Error) {
				response.Error = &moduleFailure{cmd + "_failed", err.Error()}
			}
		}
		if e := json.NewEncoder(w).Encode(response); e != nil {
			return e
		}
	} else if human != "" {
		if _, e := fmt.Fprintln(w, strings.TrimRight(human, "\n")); e != nil {
			return e
		}
	}
	return err
}

// findModule returns the nearest directory with a go.mod, from dir upwards.
func findModule(dir string) (string, error) {
	for {
		st, err := os.Stat(filepath.Join(dir, "go.mod"))
		if err == nil && st.Mode().IsRegular() {
			return dir, nil
		}
		if err != nil && !os.IsNotExist(err) {
			return "", err
		}
		next := filepath.Dir(dir)
		if next == dir {
			return "", moduleError("no_module", errors.New("no go.mod or go.work found; run from inside a Go module"))
		}
		dir = next
	}
}

// findWorkspace returns the directory of the active go.work and the directories
// of its modules, for a command that runs beside the modules of a workspace
// rather than inside one. It returns "" if dir is not in a workspace.
func findWorkspace(dir string) (string, []string) {
	root, modules, err := core.Workspace(dir)
	if err != nil || root == "" {
		return "", nil
	}
	if rel, err := filepath.Rel(root, dir); err != nil || !filepath.IsLocal(rel) {
		return "", nil // GOWORK names a workspace somewhere else
	}
	for i, m := range modules {
		if rel, err := filepath.Rel(root, m); err == nil {
			modules[i] = filepath.ToSlash(rel)
		}
	}
	return root, modules
}

// worksOnPackages reports whether a command needs only package patterns, which
// can name packages of several modules, and not one module's own files.
func worksOnPackages(cmd string, args []string) bool {
	switch cmd {
	case "scan", "rules", "try", "doctor":
		return true
	case "verify":
		return namesPackages(args)
	}
	return false
}

// dispatchModule runs a command in the module's root. A command that takes long
// can write results to live, if it is not nil, before it returns the rest.
func dispatchModule(cmd string, args []string, live io.Writer) (result any, human string, err error) {
	cwd, err := os.Getwd()
	if err != nil {
		return nil, "", err
	}
	root, err := findModule(cwd)
	var failure *moduleFailure
	if errors.As(err, &failure) && failure.Code == "no_module" {
		if workspace, modules := findWorkspace(cwd); workspace != "" {
			root, err = workspace, nil
			if !worksOnPackages(cmd, args) {
				err = moduleError("no_module", fmt.Errorf("vergo %s works on one module, and this is a Go workspace; run it inside one of its modules: %s", cmd, strings.Join(modules, ", ")))
			}
		} else if cmd == "doctor" {
			root, err = cwd, nil // The tools can be checked anywhere.
		}
	}
	if err != nil {
		return nil, "", err
	}
	// Existing low-level check paths are relative to the working directory.
	// Each process runs one module command, with platform checks serialized.
	if err = os.Chdir(root); err != nil {
		return nil, "", err
	}
	defer func() { err = errors.Join(err, os.Chdir(cwd)) }()
	switch cmd {
	case "scan":
		return scanModule(root, args)
	case "prove":
		return proveModule(root, args)
	case "rules":
		return rulesModule(root, args)
	case "try":
		return tryModule(root, args)
	case "add":
		return addModule(root, args)
	case "connect":
		return connectModule(root, args)
	case "explain":
		return explainModule(root, args)
	case "conform":
		return conformModule(root, args)
	case "regress":
		return regressModule(root, args)
	case "temporal":
		return temporalModule(args)
	case "inspect":
		return inspectMBTModule(root, args)
	case "plan":
		return planModule(root, args)
	case "shrink":
		return runReplay(root, args, true)
	case "hunt":
		return huntModule(root, args, os.Stderr)
	case "export":
		return exportModule(root, args)
	case "replay":
		return replayModule(root, args)
	case "verify", "status":
		return verifyModule(root, args, cmd == "status", live)
	}
	if cmd == "doctor" {
		return doctorModule(root, args)
	}
	if len(args) != 0 {
		return nil, "", moduleError("invalid_arguments", errors.New(moduleHelp[cmd]))
	}
	if err := manifest.Init(root); err != nil {
		if os.IsExist(err) {
			return nil, "", moduleError("already_initialized", errors.New("vergo.yaml exists; use vergo scan ./... or vergo add"))
		}
		return nil, "", err
	}
	return map[string]string{"path": manifest.Filename}, "Created vergo.yaml. Run vergo scan ./... to find targets.", nil
}

func doctorModule(root string, args []string) (any, string, error) {
	f := flag.NewFlagSet("doctor", flag.ContinueOnError)
	f.SetOutput(io.Discard)
	needsLean := f.Bool("require-lean", false, "fail if Lean is missing")
	if f.Parse(args) != nil || f.NArg() != 0 {
		return nil, "", moduleError("invalid_arguments", errors.New(moduleHelp["doctor"]))
	}
	info := map[string]string{"root": root}
	cmd := exec.Command("go", "env", "-json", "GOOS", "GOARCH", "GOVERSION", "GOWORK", "GOMOD", "CGO_ENABLED")
	b, err := cmd.Output()
	if err != nil {
		return info, "", moduleError("go_unavailable", fmt.Errorf("check Go installation and workspace with go env: %w", err))
	}
	if err = json.Unmarshal(b, &info); err != nil {
		return info, "", err
	}
	moduleLine := info["GOMOD"]
	if _, e := os.Stat(filepath.Join(root, "go.mod")); os.IsNotExist(e) {
		moduleLine = "none here. Run vergo doctor inside a Go module to check that too."
		if workspace, modules := findWorkspace(root); workspace != "" {
			moduleLine = "none here, the workspace has " + strings.Join(modules, ", ")
		}
	} else if info["GOMOD"] != filepath.Join(root, "go.mod") {
		return info, "", moduleError("module_inactive", errors.New("go env GOMOD does not select this module; check workspace and GO111MODULE"))
	}
	info["vergo_go_version"] = runtime.Version()
	vergoLine := "built with " + info["vergo_go_version"]
	if advice := staleBuildAdvice(info["vergo_go_version"], info["GOVERSION"]); advice != "" {
		info["warning"] = advice
		vergoLine += "\nWarning  " + advice
	}
	var e error
	info["lean"], info["lean_sha256"], e = leanIdentity()
	if info["lean"] == "" {
		info["lean"] = "unavailable"
	}
	leanLine := info["lean"]
	if e != nil {
		// Like Quint, Lean is needed for a part of Vergo only.
		why := strings.TrimSuffix(strings.Replace(e.Error(), ", and vergo doctor to check your tools", "", 1), ".")
		info["lean"], info["lean_error"] = "unavailable", why
		leanLine = "unavailable. Only proofs need it. vergo scan, rules and try and tests against Quint models work without it. " + why + "."
		if *needsLean {
			err = moduleError("lean_unavailable", errors.New(why))
		}
	}
	if info["GOWORK"] == "" {
		info["GOWORK"] = "none"
	}
	// Quint is optional: report readiness but never fail doctor for it.
	quintLine := inspectQuint(info)
	return info, fmt.Sprintf("Module   %s\nGo       %s (%s/%s)\nVergo    %s\nWorkspace %s\nLean     %s\nQuint    %s\ngoint    %s\nJava 21  %s. Only checks with bmc_backend: apalache need it.", moduleLine, info["GOVERSION"], info["GOOS"], info["GOARCH"], vergoLine, info["GOWORK"], leanLine, quintLine, inspectGoint(info), info["apalache_java21"]), err
}

// inspectGoint does the same as inspectQuint for goint.
func inspectGoint(info map[string]string) string {
	const use = "Only the bounded check and temporal checks of Quint models need it."
	info["goint"] = "unavailable"
	g, err := quint.ResolveGoint()
	if errors.Is(err, exec.ErrNotFound) && os.Getenv("VERGO_GOINT_BIN") == "" {
		return "unavailable. " + use + " Run vergo setup -quint to install it."
	}
	if err == nil {
		info["goint_bin"] = g.Bin
		ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
		defer cancel()
		var version string
		if version, err = g.Version(ctx); err == nil {
			info["goint"] = version
			return version
		}
		err = fmt.Errorf("%s does not work: %w", g.Bin, err)
	}
	info["goint_error"] = err.Error()
	return fmt.Sprintf("unavailable. %s %.500s", use, strings.Join(strings.Fields(err.Error()), " "))
}

// inspectQuint records optional Quint and Java readiness in info. It returns a
// line for people, which says what to do if Quint is missing or does not work.
func inspectQuint(info map[string]string) string {
	info["quint"], info["apalache_java21"] = "unavailable", "unavailable"
	// Apalache runs with this JAVA_HOME when set, otherwise the PATH java.
	javaBin := "java"
	if home := quint.JavaHome(); home != "" {
		javaBin = filepath.Join(home, "bin", "java")
	}
	if quint.JavaMajor(context.Background(), javaBin, 5*time.Second) >= 21 {
		info["apalache_java21"] = "available"
	}
	const use = "Only tests of Go code against a Quint model need it."
	runner, err := quint.Resolve()
	if errors.Is(err, exec.ErrNotFound) && os.Getenv("VERGO_QUINT_BIN") == "" {
		return "unavailable. " + use + " Run vergo setup -quint to install it."
	}
	if err == nil {
		info["quint_bin"] = runner.Bin
		ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
		defer cancel()
		var version string
		if version, err = runner.Version(ctx); err == nil {
			info["quint"] = version
			return version
		}
		err = fmt.Errorf("%s does not work: %w", runner.Bin, err)
	}
	info["quint_error"] = err.Error()
	return fmt.Sprintf("unavailable. %s %.500s", use, strings.Join(strings.Fields(err.Error()), " "))
}
