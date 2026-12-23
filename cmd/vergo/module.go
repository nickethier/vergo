package main

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"time"

	"github.com/nickethier/vergo/internal/manifest"
	"github.com/nickethier/vergo/internal/quint"
)

const moduleUsage = `Vergo module commands (all accept --json)
  vergo demo                                     watch Vergo find a bug in a small example
  vergo setup                                    install Lean and write a guide for coding agents
  vergo doctor                                   inspect Go, Lean and the active module
  vergo scan [./...]                             discover candidates without Lean
  vergo rules [-run REGEXP] [./...]              list the Go rules in _test.go files
  vergo try [-run REGEXP] [./...]                look for inputs that break Go rules, without Lean
  vergo init                                     create vergo.yaml
  vergo init-quint                               scaffold a bounded Quint and Go test
  vergo add ./pkg:Func --name ID                 register and scaffold a target
  vergo explain ID                               inspect obligations or model and test evidence
  vergo conform -target ID                       compare compiled Go with the generated Lean model
  vergo replay [-allow-drift] FILE               rerun stored native conformance inputs
  vergo replay -target ID [-test NAME] FILE      replay a Quint MBT trace
  vergo regress <add|list|check> -target ID     manage historical MBT regressions
  vergo temporal -spec FILE -property NAME      diagnose temporal properties using TLC
  vergo shrink -target ID [-test NAME] FILE      minimize a reproducible MBT mismatch
  vergo inspect -target ID -test NAME            run a trusted MBT test to inspect its settings
  vergo plan [ID ...]                            inspect resolved verification settings
  vergo export -expect go|lean -out TEST FILE    export a reviewed counterexample as a Go test
  vergo verify [ID ...]                          run fresh checks on declared platforms
  vergo verify [-run REGEXP] ./...               prove the Go rules in _test.go files
  vergo status [ID ...]                          inspect receipts without rerunning proofs
  vergo version                                  show the Vergo version and the Go version that built it

Package and file paths are relative to the nearest go.mod.
Run vergo <command> --help for details.

Low-level commands`

var moduleHelp = map[string]string{
	"inspect":    "vergo inspect -target ID -test NAME [--json]\nRuns trusted Go code. Select one manifest test that calls mbt.Run directly. Stops that mbt.Run before replay or generation. Other test code still runs. Reports settings and linked Quint differences without issuing receipts. Use plan for static inspection.",
	"init-quint": "vergo init-quint [--json]\nCreate a bounded Quint and Go MBT starter in a fresh Go module. Creates vergo.yaml and quintstarter/ without overwriting files.",
	"temporal":   "vergo temporal -spec FILE -property NAME [-module M] [-init init] [-step step] [-timeout 2m] [--json]\nExperimental TLC diagnostic for finite models. No verification receipt.",
	"regress":    "vergo regress add -target ID [-test NAME] -expect itf FILE [--json]\nvergo regress list|check -target ID [-test NAME] [--json]\nRuns a trusted MBT test. Review the expected ITF states before adding a passing case to its RegressionsDir.",

	"doctor":  "vergo doctor [--json]\nInspect Go, Lean 4.22.0, the workspace and module root.",
	"setup":   "vergo setup [-yes] [-lean=false] [-guide=false] [--json]\nInstall Lean 4.22.0 for Vergo and write VERGO.md, a guide for coding agents, into the module. Adds a short section to an existing AGENTS.md or CLAUDE.md, or creates AGENTS.md if there is neither. Shows the plan and asks first. Does nothing without -yes if it cannot ask.\nLean goes to .vergo in your home directory, or to $VERGO_HOME. Only Vergo uses it: an existing Lean, elan and PATH stay as they are. Nothing is downloaded if Lean 4.22.0 already works.\n-lean=false or -guide=false leaves out that part.",
	"init":    "vergo init [--json]\nCreate vergo.yaml in the module root without overwriting files.",
	"scan":    "vergo scan [./... | ./pkg:Func[Type]] [--all-blockers] [--json]\nDiscover supported functions and explain blockers. Does not invoke Lean.\nWith --all-blockers, list every known blocker of each blocked function, not only the first.",
	"rules":   "vergo rules [-run REGEXP] [./...] [--json]\nList functions named RuleXxx in _test.go files. A rule takes the inputs to cover and returns a single bool. Reports whether Vergo can model each one. Does not run Lean or prove anything. Exits 1 if a RuleXxx function has another signature.",
	"demo":    "vergo demo [-dir DIR] [--json]\nRun vergo try on a small example whose tests pass, show the input that breaks its rule, then fix it. Proves the fix if Lean 4.22.0 is installed. Works outside a Go module. -dir creates the example in a new directory and keeps it.",
	"try":     "vergo try [-run REGEXP] [-n 10000] [-time 5s] [-seed 42] [-save] [./...] [--json]\nCall each Go rule with edge cases and random inputs, up to -n inputs or -time per rule. Prints a simplified failing input. -save writes it as a Go test next to the rule. Runs trusted Go code, but no tests and no TestMain. Needs no Lean. Exits 1 if a rule is broken or could not be tried.",
	"add":     "vergo add ./pkg:Func --name ID [--contract EXISTING] [--proof EXISTING] [--json]\nSelect a function or Type.Method. Use vergo add . --machine Type.A,Type.B --name ID for a group. Advanced options include --profile, --spec and repeatable --helper-proof.",
	"explain": "vergo explain ID|./pkg:Func [--json]\nInspect a Lean signature or a Quint or Go test plan and recorded evidence. No checks rerun. Use status for a pass/fail gate.",
	"conform": "vergo conform -target ID -heap FILE [--json]\nvergo conform -target ID [-samples 1000] [-seed 42] [-fuzz 30s] [-domain FILE] [-oracle FILE | -admit FILE] [--json]\nvergo conform -target ID -traces N [-depth 20] [-seed 42] [-oracle FILE] [--json]\nExecute trusted Go and Lean code on every declared platform. Exit 1 for divergence, 2 for incomplete runs.",
	"plan":    "vergo plan [ID ...] [--json]\nShow resolved settings without executing tests or proofs.",
	"shrink":  "vergo shrink -target ID [-test NAME] [-budget 32] FILE.itf.json [--json]\nReplay a trusted MBT test and search for a shorter execution with the same mismatch. Writes a new file under .vergo/failures.",
	"replay":  "vergo replay -target ID [-test NAME] [-shrink [-budget 32]] FILE.itf.json [--json]\nRun the selected manifest test against one Quint trace. This does not issue verification receipts.\nvergo replay [-allow-drift | -shrink [-budget 32] [-admit FILE]] FILE [--json]\nReplay saved cases against a trusted manifest target. Require matching build, model and contract unless -allow-drift is set. Heap artifacts require exact fingerprints and do not support shrinking.",
	"export":  "vergo export -expect go|lean -out PATH_test.go FILE [--json]\nReplay a trusted differential failure twice and create a new test in its target package.",
	"verify":  "vergo verify [ID ...] [--json [--full]]\nRun all selected checks. Lean files are executable. Only run trusted code or use an isolated environment.\n--json reports each outcome, its first errors and the command to rerun. --full adds the inputs and report that the receipt records.\n\nvergo verify [-run REGEXP] ./... [--json]\nWith a package pattern or -run, prove the functions named RuleXxx in _test.go files instead. Each rule is proved, broken (a failing input is shown) or not proved yet. Exits 1 unless every selected rule is proved. Uses the active Go platform and stores no receipts.",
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
	if slices.Contains(args, "--help") || slices.Contains(args, "-h") {
		human = moduleHelp[cmd]
		result = map[string]string{"help": human}
	} else if cmd == "version" {
		result, human, err = versionModule(args)
	} else if cmd == "setup" {
		result, human, err = setupModule(args, asJSON)
	} else if cmd == "demo" {
		result, human, err = demoModuleCommand(args)
	} else {
		result, human, err = dispatchModule(cmd, args)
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
			return "", moduleError("no_module", errors.New("no go.mod found; run from inside a Go module"))
		}
		dir = next
	}
}

func dispatchModule(cmd string, args []string) (result any, human string, err error) {
	cwd, err := os.Getwd()
	if err != nil {
		return nil, "", err
	}
	root, err := findModule(cwd)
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
	case "rules":
		return rulesModule(root, args)
	case "try":
		return tryModule(root, args)
	case "add":
		return addModule(root, args)
	case "init-quint":
		return initQuintModule(root, args)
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
	case "export":
		return exportModule(root, args)
	case "replay":
		return replayModule(root, args)
	case "verify", "status":
		return verifyModule(root, args, cmd == "status")
	}
	if len(args) != 0 {
		return nil, "", moduleError("invalid_arguments", errors.New(moduleHelp[cmd]))
	}
	if cmd == "doctor" {
		return doctorModule(root)
	}
	if err := manifest.Init(root); err != nil {
		if os.IsExist(err) {
			return nil, "", moduleError("already_initialized", errors.New("vergo.yaml exists; use vergo scan ./... or vergo add"))
		}
		return nil, "", err
	}
	return map[string]string{"path": manifest.Filename}, "Created vergo.yaml. Run vergo scan ./... to find targets.", nil
}

func doctorModule(root string) (any, string, error) {
	info := map[string]string{"root": root}
	cmd := exec.Command("go", "env", "-json", "GOOS", "GOARCH", "GOVERSION", "GOWORK", "GOMOD", "CGO_ENABLED")
	b, err := cmd.Output()
	if err != nil {
		return info, "", moduleError("go_unavailable", fmt.Errorf("check Go installation and workspace with go env: %w", err))
	}
	if err = json.Unmarshal(b, &info); err != nil {
		return info, "", err
	}
	if info["GOMOD"] != filepath.Join(root, "go.mod") {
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
	if e != nil {
		err = moduleError("lean_unavailable", fmt.Errorf("%w. Only proofs need Lean", e))
	}
	if info["lean"] == "" {
		info["lean"] = "unavailable"
	}
	if info["GOWORK"] == "" {
		info["GOWORK"] = "none"
	}
	// Quint is optional: report readiness but never fail doctor for it.
	inspectQuint(info)
	return info, fmt.Sprintf("Module   %s\nGo       %s (%s/%s)\nVergo    %s\nWorkspace %s\nLean     %s\nQuint    %s\nApalache Java 21 %s", info["GOMOD"], info["GOVERSION"], info["GOOS"], info["GOARCH"], vergoLine, info["GOWORK"], info["lean"], info["quint"], info["apalache_java21"]), err
}

// inspectQuint records optional Quint and Apalache readiness in info.
func inspectQuint(info map[string]string) {
	info["quint"], info["apalache_java21"] = "unavailable", "unavailable"
	runner, err := quint.Resolve()
	if err != nil {
		return
	}
	info["quint_bin"] = runner.Bin
	ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
	defer cancel()
	if version, err := runner.Version(ctx); err == nil {
		info["quint"] = version
	}
	// Apalache runs with the runner's JAVA_HOME when set, otherwise the PATH java.
	javaBin := "java"
	if runner.JavaHome != "" {
		javaBin = filepath.Join(runner.JavaHome, "bin", "java")
	}
	if javaMajor(javaBin) >= 21 {
		info["apalache_java21"] = "available"
	}
}

// javaMajor returns the major version reported by javaBin -version, or 0.
func javaMajor(javaBin string) int {
	ctx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
	defer cancel()
	out, err := exec.CommandContext(ctx, javaBin, "-version").CombinedOutput()
	if err != nil {
		return 0
	}
	_, rest, ok := strings.Cut(string(out), `version "`)
	if !ok {
		return 0
	}
	version, _, _ := strings.Cut(rest, `"`)
	major, _, _ := strings.Cut(version, ".")
	major, _, _ = strings.Cut(major, "-")
	n, _ := strconv.Atoi(major)
	return n
}
