// Command rulebench proves a fixed set of Go rules about a small service and
// reports how many vergo verify settles.
//
//	go run ./internal/rulebench          # print the report
//	go run ./internal/rulebench -write   # rewrite docs/rule-coverage.md
//	go run ./internal/rulebench -native  # run on this platform and compare
//
// With -native, the results are for the platform it runs on instead of
// linux/amd64. It fails if a rule that the page calls settled is not settled
// here. Add -run REGEXP to check only some of the rules.
//
// It needs Lean, on PATH or from vergo setup, and runs the service's code. It downloads nothing.
package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"slices"
	"strings"

	"github.com/nickethier/vergo/internal/core"
	"go.yaml.in/yaml/v3"
)

const (
	pinFile    = "testdata/rules/rules.yaml"
	serviceDir = "testdata/rules/shop"
	reportFile = "docs/rule-coverage.md"
)

// buildContext fixes the platform, so the results do not depend on the host.
var buildContext = map[string]string{
	"GOOS": "linux", "GOARCH": "amd64", "CGO_ENABLED": "0", "GOWORK": "off", "GOFLAGS": "", "GO111MODULE": "on",
}

// pin is one rule and what is known about it.
type pin struct {
	Name  string `yaml:"name"`
	Topic string `yaml:"topic"`
	// False says why the rule does not hold, or is empty if it does.
	False string `yaml:"false"`
}

const (
	proved   = "proved"
	broken   = "broken"
	unproved = "unproved"
	blocked  = "blocked"
)

type result struct {
	pin
	status string
	reason string
}

func main() {
	write := flag.Bool("write", false, "rewrite "+reportFile)
	native := flag.Bool("native", false, "use this computer's platform and compare with "+reportFile)
	only := flag.String("run", "", "with -native, check only the rules that match this regular `expression`")
	flag.Parse()
	if err := run(*write, *native, *only); err != nil {
		fmt.Fprintln(os.Stderr, "rulebench:", err)
		os.Exit(1)
	}
}

func run(write, native bool, only string) error {
	if native && write || !native && only != "" {
		return errors.New("-write needs every rule on linux/amd64, so it excludes -native and -run, and -run needs -native")
	}
	selected, err := regexp.Compile(only)
	if err != nil {
		return err
	}
	pins, err := readPins(pinFile)
	if err != nil {
		return fmt.Errorf("run rulebench from the repository root: %w", err)
	}
	work, err := os.MkdirTemp("", "vergo-rulebench-*")
	if err != nil {
		return err
	}
	defer os.RemoveAll(work)
	vergo := filepath.Join(work, "vergo")
	// Build for the host, before the context is fixed.
	if out, err := exec.Command("go", "build", "-o", vergo, "./cmd/vergo").CombinedOutput(); err != nil {
		return fmt.Errorf("build vergo: %w\n%s", err, out)
	}
	for name, value := range buildContext {
		if native && (name == "GOOS" || name == "GOARCH") {
			value = map[string]string{"GOOS": runtime.GOOS, "GOARCH": runtime.GOARCH}[name]
		}
		if err := os.Setenv(name, value); err != nil {
			return err
		}
	}
	found, err := core.Rules(serviceDir, nil, "./...")
	if err != nil {
		return err
	}
	pins = slices.DeleteFunc(pins, func(p pin) bool { return !selected.MatchString(p.Name) })
	rules := slices.DeleteFunc(found.Rules, func(r core.Rule) bool { return !selected.MatchString(r.Name) })
	verdicts, err := verify(vergo, only)
	if err != nil {
		return err
	}
	results, err := combine(pins, rules, verdicts)
	if err != nil {
		return err
	}
	if native {
		return compare(results)
	}
	goVersion, err := exec.Command("go", "env", "GOVERSION").Output()
	if err != nil {
		return err
	}
	page := render(results, strings.TrimSpace(string(goVersion)))
	if write {
		previous, err := os.ReadFile(reportFile)
		if err != nil && !errors.Is(err, os.ErrNotExist) {
			return err
		}
		if err := os.WriteFile(reportFile, []byte(page), 0o644); err != nil {
			return err
		}
		return regressions(string(previous), results)
	}
	_, err = os.Stdout.WriteString(page)
	return err
}

// compare prints the results and fails if this platform settles less than the
// page, which is for linux/amd64.
func compare(results []result) error {
	page, err := os.ReadFile(reportFile)
	if err != nil {
		return err
	}
	counts := map[string]int{}
	for _, r := range results {
		counts[r.status]++
		fmt.Printf("%-9s %s\n", r.status, r.Name)
	}
	fmt.Printf("\n%d proved, %d broken, %d unproved, %d blocked (%s/%s)\n", counts[proved], counts[broken], counts[unproved], counts[blocked], runtime.GOOS, runtime.GOARCH)
	return regressions(string(page), results)
}

func readPins(name string) ([]pin, error) {
	data, err := os.ReadFile(name)
	if err != nil {
		return nil, err
	}
	var file struct {
		Rules []pin `yaml:"rules"`
	}
	decoder := yaml.NewDecoder(bytes.NewReader(data))
	decoder.KnownFields(true)
	if err := decoder.Decode(&file); err != nil {
		return nil, fmt.Errorf("%s: %w", name, err)
	}
	last := ""
	for _, p := range file.Rules {
		if p.Name == "" || p.Topic == "" || p.Name == last {
			return nil, fmt.Errorf("%s: missing name or topic, or repeated rule, at %q", name, p.Name)
		}
		if p.Name < last {
			return nil, fmt.Errorf("%s: %s must come before %s, because the rules are sorted by name", name, p.Name, last)
		}
		last = p.Name
	}
	return file.Rules, nil
}

// regressions names the rules that the previous page settled and results do not.
func regressions(previous string, results []result) error {
	var errs []error
	for _, r := range results {
		_, row, _ := strings.Cut(previous, "\n| `"+r.Name+"` | ")
		row, _, _ = strings.Cut(row, "\n")
		cells := strings.Split(row, " | ")
		if len(cells) < 2 || r.status == proved || r.status == broken {
			continue
		}
		if was := cells[1]; was == proved || was == broken {
			errs = append(errs, fmt.Errorf("%s was %s and is now %s: %s", r.Name, was, r.status, r.reason))
		}
	}
	return errors.Join(errs...)
}

// verdict is the part of a rule in `vergo verify --json` that the report uses.
type verdict struct {
	Name   string `json:"name"`
	Status string `json:"status"`
	Reason struct {
		Code    string `json:"code"`
		Message string `json:"message"`
		Details string `json:"details"`
	} `json:"reason"`
}

func verify(vergo, only string) ([]verdict, error) {
	// The report should depend on the proofs more than on the computer.
	cmd := exec.Command(vergo, "verify", "--json", "-timeout", "5m", "-run", only, "./...")
	cmd.Dir = serviceDir
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	// The command fails when any rule is not proved, so rely on its report.
	out, runErr := cmd.Output()
	var report struct {
		Result struct {
			Rules []verdict `json:"rules"`
		} `json:"result"`
	}
	if err := json.Unmarshal(out, &report); err != nil || len(report.Result.Rules) == 0 {
		return nil, fmt.Errorf("vergo verify gave no results: %w\n%s%s", errors.Join(runErr, err), out, stderr.Bytes())
	}
	return report.Result.Rules, nil
}

// combine puts the verdicts in pin order. It fails if the pins and the rules
// differ, or if Vergo contradicts what is known about a rule.
func combine(pins []pin, rules []core.Rule, verdicts []verdict) ([]result, error) {
	if len(rules) != len(pins) || len(verdicts) != len(pins) {
		return nil, fmt.Errorf("%s lists %d rules, but %s has %d and vergo verify reported %d", pinFile, len(pins), serviceDir, len(rules), len(verdicts))
	}
	var out []result
	var errs []error
	for _, p := range pins {
		i := slices.IndexFunc(rules, func(r core.Rule) bool { return r.Name == p.Name })
		j := slices.IndexFunc(verdicts, func(v verdict) bool { return v.Name == p.Name })
		if i < 0 || j < 0 {
			errs = append(errs, fmt.Errorf("%s is in %s but not in %s", p.Name, pinFile, serviceDir))
			continue
		}
		rule, v := rules[i], verdicts[j]
		r := result{pin: p}
		switch {
		case v.Status == proved && p.False != "":
			errs = append(errs, fmt.Errorf("UNSOUND: %s was proved, but it is false: %s", p.Name, p.False))
		case v.Status == broken && p.False == "":
			errs = append(errs, fmt.Errorf("%s has a failing input, but %s says that it holds", p.Name, pinFile))
		case v.Reason.Code == "check_error":
			errs = append(errs, fmt.Errorf("%s: %s\n%s", p.Name, v.Reason.Message, v.Reason.Details))
		case v.Status == proved:
			r.status = proved
		case v.Status == broken:
			r.status, r.reason = broken, p.False
		case rule.Status == core.RuleBlocked:
			r.status, r.reason = blocked, rule.Issue.Message
		case v.Status == blocked:
			r.status, r.reason = blocked, v.Reason.Message
		default:
			r.status, r.reason = unproved, v.Reason.Message
		}
		out = append(out, r)
	}
	return out, errors.Join(errs...)
}
