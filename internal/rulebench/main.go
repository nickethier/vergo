// Command rulebench proves a fixed set of Go rules about a small service and
// reports how many vergo verify settles.
//
//	go run ./internal/rulebench          # print the report
//	go run ./internal/rulebench -write   # rewrite docs/rule-coverage.md
//	go run ./internal/rulebench -since v0.4.0
//	go run ./internal/rulebench -native  # run on this platform and compare
//
// With -since it also builds that version of Vergo, tries it on the rules that
// this one does not settle, and fails if the older one settles any of them.
// Add -part 1/4 to do that for the first of four parts of the rules.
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
	// Lost says why Vergo no longer settles a rule that a release settled. It
	// is for a loss that is meant to stay, and is empty otherwise.
	Lost string `yaml:"lost"`
	// ARM64 says why Vergo refuses the rule on arm64 only, or is empty.
	ARM64 string `yaml:"arm64"`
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
	since := flag.String("since", "", "fail if this version, such as a release tag, settles more of the rules")
	native := flag.Bool("native", false, "use this computer's platform and compare with "+reportFile)
	only := flag.String("run", "", "with -native, check only the rules that match this regular `expression`")
	part := flag.String("part", "", "with -since or -native, check only this part of the rules, such as 1/4")
	flag.Parse()
	if err := run(*write, *since, *native, *only, *part); err != nil {
		fmt.Fprintln(os.Stderr, "rulebench:", err)
		os.Exit(1)
	}
}

func run(write bool, since string, native bool, only, part string) error {
	if native && (write || since != "") || !native && only != "" {
		return errors.New("-write and -since need every rule on linux/amd64, so they exclude -native and -run, and -run needs -native")
	}
	if part != "" && (only != "" || since == "" && !native) {
		return errors.New("-part needs -since or -native without -run")
	}
	selected, err := regexp.Compile(only)
	if err != nil {
		return err
	}
	pins, err := readPins(pinFile)
	if err != nil {
		return fmt.Errorf("run rulebench from the repository root: %w", err)
	}
	if part != "" {
		if only, err = partOf(pins, part); err != nil {
			return err
		}
		selected = regexp.MustCompile(only)
	}
	work, err := os.MkdirTemp("", "vergo-rulebench-*")
	if err != nil {
		return err
	}
	defer os.RemoveAll(work)
	// Build for the host, before the context is fixed.
	vergo, older := filepath.Join(work, "vergo"), filepath.Join(work, "older")
	if err := build(".", vergo); err != nil {
		return err
	}
	if since != "" {
		if err := buildVersion(since, filepath.Join(work, "source"), older); err != nil {
			return err
		}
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
	limit := "5m"
	if native {
		// GitHub's Intel Macs are less than half as fast as its Linux machines.
		limit = "15m"
	}
	verdicts, err := verify(vergo, only, limit)
	if err != nil {
		return err
	}
	results, err := combine(pins, rules, verdicts)
	if err != nil {
		return err
	}
	if native {
		return compare(results, runtime.GOARCH)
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
		if err := regressions(string(previous), results); err != nil {
			return err
		}
	} else if _, err := os.Stdout.WriteString(page); err != nil {
		return err
	}
	names := unsettled(results)
	if since == "" || len(names) == 0 {
		return nil
	}
	before, err := verify(older, exactly(names), "5m")
	if err != nil {
		return fmt.Errorf("%s: %w", since, err)
	}
	return lost(since, before, results)
}

// exactly returns a regular expression for these rules and no others.
func exactly(names []string) string {
	return "^(" + strings.Join(names, "|") + ")$"
}

// partOf returns a regular expression for one part of the rules, such as 1/4.
// Every rule is in exactly one of the parts.
func partOf(pins []pin, part string) (string, error) {
	var i, n int
	if _, err := fmt.Sscanf(part, "%d/%d", &i, &n); err != nil || part != fmt.Sprintf("%d/%d", i, n) || i < 1 || i > n || n > len(pins) {
		return "", fmt.Errorf("-part %s is not a part such as 1/4", part)
	}
	var names []string
	for at := i - 1; at < len(pins); at += n {
		names = append(names, pins[at].Name)
	}
	return exactly(names), nil
}

// build builds the vergo command of the checkout in dir.
func build(dir, output string) error {
	cmd := exec.Command("go", "build", "-o", output, "./cmd/vergo")
	cmd.Dir = dir
	// The go.work of the checkout has the library, unlike buildContext.
	cmd.Env = append(os.Environ(), "GOWORK=")
	if out, err := cmd.CombinedOutput(); err != nil {
		return fmt.Errorf("build vergo: %w\n%s", err, out)
	}
	return nil
}

// buildVersion does the same for an older commit, which it copies to dir.
func buildVersion(version, dir, output string) error {
	if out, err := exec.Command("git", "worktree", "add", "--detach", dir, version).CombinedOutput(); err != nil {
		return fmt.Errorf("check out %s: %w\n%s", version, err, out)
	}
	return errors.Join(build(dir, output), exec.Command("git", "worktree", "remove", "--force", dir).Run())
}

// unsettled names the rules that Vergo neither proves nor breaks, except those
// whose loss is explained.
func unsettled(results []result) []string {
	var names []string
	for _, r := range results {
		if r.status != proved && r.status != broken && r.Lost == "" {
			names = append(names, r.Name)
		}
	}
	return names
}

// lost names the unsettled rules that the older version settles.
func lost(version string, before []verdict, results []result) error {
	var errs []error
	for _, r := range results {
		i := slices.IndexFunc(before, func(v verdict) bool { return v.Name == r.Name })
		if i < 0 {
			continue
		}
		// It is no loss that a false rule is not proved any more.
		if was := before[i].Status; was == broken || was == proved && r.False == "" {
			errs = append(errs, fmt.Errorf("%s was %s in %s and is now %s: %s", r.Name, was, version, r.status, r.reason))
		}
	}
	return errors.Join(errs...)
}

// compare prints the results and fails if this platform settles less than the
// page, which is for linux/amd64.
func compare(results []result, arch string) error {
	page, err := os.ReadFile(reportFile)
	if err != nil {
		return err
	}
	counts := map[string]int{}
	for _, r := range results {
		counts[r.status]++
		fmt.Printf("%-9s %s\n", r.status, r.Name)
	}
	fmt.Printf("\n%d proved, %d broken, %d unproved, %d blocked (%s/%s)\n", counts[proved], counts[broken], counts[unproved], counts[blocked], runtime.GOOS, arch)
	return regressions(string(page), expected(results, arch))
}

// expected leaves out the rules that Vergo refuses on arch for a known reason.
func expected(results []result, arch string) []result {
	return slices.DeleteFunc(slices.Clone(results), func(r result) bool {
		return arch == "arm64" && r.ARM64 != "" && r.status == blocked
	})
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

// verify runs a vergo command on the rules that match run, or on all of them.
// Lean gets at most limit for each rule.
func verify(vergo, run, limit string) ([]verdict, error) {
	// The report should depend on the proofs more than on the computer.
	args := []string{"verify", "--json", "-timeout", limit}
	if run != "" {
		args = append(args, "-run", run)
	}
	cmd := exec.Command(vergo, append(args, "./...")...)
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
