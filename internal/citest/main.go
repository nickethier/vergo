// Command citest runs one shard of the test suite, several tests at a time.
//
//	go run ./internal/citest -shard 1/3 -record ran.txt   # run the first of three shards
//	go run ./internal/citest -check ran-1.txt ran-2.txt   # require every test exactly once
//	go run ./internal/citest -tags stdlib -only-tagged    # run the tests that only the tag adds
//	go run ./internal/citest -race ./internal/quint ./specs # run some packages with the race detector
//	go run ./internal/citest -C pkg                       # run the tests of the module in pkg
//	go run ./internal/citest -lean-results DIR -exec CMD  # run a command that uses Lean
//
// Each test runs in its own process, because many tests change the working
// directory or environment and cannot use t.Parallel. Shards are computed from
// the compiled test binaries, so a new test joins a shard without any setup.
package main

import (
	_ "embed"
	"errors"
	"flag"
	"fmt"
	"os"
	"os/exec"
	"path"
	"path/filepath"
	"regexp"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"
)

// conformanceTest dominates the suite, so each of its suites runs separately.
// The test itself requires the directories to match its reviewed inventory.
const (
	conformanceTest   = "TestConformance"
	conformanceSuites = "testdata/conformance/*/suite.yaml"
)

// seconds.txt only balances the shards. A stale or missing entry cannot drop a test.
//
//go:embed seconds.txt
var secondsFile string

// unit is one test, or one conformance suite, run in its own process.
type unit struct{ pkg, test string }

func (u unit) String() string { return u.pkg + " " + u.test }

// pattern matches only this unit.
func (u unit) pattern() string {
	parts := strings.Split(u.test, "/")
	for i, part := range parts {
		parts[i] = "^" + regexp.QuoteMeta(part) + "$"
	}
	return strings.Join(parts, "/")
}

// binary is a compiled test package.
type binary struct{ path, dir string }

// build says which test packages to compile, and how.
type build struct {
	tags string
	race bool
	// packages are patterns for the go command. None means every package.
	packages []string
}

func main() {
	shard := flag.String("shard", "1/1", "shard to run, as index/count")
	tags := flag.String("tags", "", "build tags")
	onlyTagged := flag.Bool("only-tagged", false, "run only the tests that -tags adds")
	jobs := flag.Int("j", runtime.NumCPU(), "tests to run at once")
	timeout := flag.Duration("timeout", 30*time.Minute, "limit for each test")
	race := flag.Bool("race", false, "build the tests with the race detector")
	execute := flag.Bool("exec", false, "run the command in the arguments instead of tests, for use with -lean-results")
	record := flag.String("record", "", "write the tests that ran to this file")
	check := flag.Bool("check", false, "require the record files in the arguments to cover every test exactly once")
	results := flag.String("lean-results", "", "directory for remembered results of Lean, see internal/leancache")
	module := flag.String("C", ".", "directory of the module to test")
	flag.Parse()
	err := func() error {
		if err := os.Chdir(*module); err != nil {
			return err
		}
		if *check {
			return checkRecords(*tags, flag.Args())
		}
		if *execute && flag.NArg() == 0 {
			return errors.New("-exec needs a command")
		}
		index, count, err := parseShard(*shard)
		if err != nil {
			return err
		}
		if *results != "" {
			cleanup, err := rememberLean(*results)
			if err != nil {
				return err
			}
			defer cleanup()
		}
		if *execute {
			cmd := exec.Command(flag.Arg(0), flag.Args()[1:]...)
			cmd.Stdin, cmd.Stdout, cmd.Stderr = os.Stdin, os.Stdout, os.Stderr
			return cmd.Run()
		}
		tests := build{tags: *tags, race: *race, packages: flag.Args()}
		return runShard(tests, *onlyTagged, index, count, max(1, *jobs), *timeout, *record)
	}()
	if err != nil {
		fmt.Fprintln(os.Stderr, "citest:", err)
		os.Exit(1)
	}
}

func parseShard(s string) (index, count int, err error) {
	a, b, ok := strings.Cut(s, "/")
	index, errA := strconv.Atoi(a)
	count, errB := strconv.Atoi(b)
	if !ok || errA != nil || errB != nil || index < 1 || index > count {
		return 0, 0, fmt.Errorf("invalid shard %q, want index/count such as 1/3", s)
	}
	return index, count, nil
}

func runShard(tests build, onlyTagged bool, index, count, jobs int, timeout time.Duration, record string) error {
	units, binaries, cleanup, err := discover(tests)
	if err != nil {
		return err
	}
	defer cleanup()
	if onlyTagged {
		untagged := tests
		untagged.tags = ""
		always, _, cleanup, err := discover(untagged)
		if err != nil {
			return err
		}
		cleanup()
		if units = without(units, always); len(units) == 0 {
			return fmt.Errorf("-tags %q adds no tests", tests.tags)
		}
	}
	seconds, err := parseSeconds(secondsFile)
	if err != nil {
		return err
	}
	mine := split(units, seconds, count)[index-1]
	fmt.Printf("shard %d/%d: %d of %d tests, %d at a time\n", index, count, len(mine), len(units), jobs)

	var (
		mu     sync.Mutex
		wg     sync.WaitGroup
		ran    []string
		failed []string
		queue  = make(chan unit)
	)
	for range jobs {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for u := range queue {
				start := time.Now()
				status, out := runUnit(u, binaries[u.pkg], timeout)
				mu.Lock()
				fmt.Printf("%-7s %7.1fs  %s\n", status, time.Since(start).Seconds(), u)
				if status == "PASS" || status == "SKIP" {
					ran = append(ran, u.String())
				} else {
					failed = append(failed, u.String())
					fmt.Printf("%s\n", out)
				}
				mu.Unlock()
			}
		}()
	}
	for _, u := range mine {
		queue <- u
	}
	close(queue)
	wg.Wait()

	if record != "" {
		slices.Sort(ran)
		if err := os.WriteFile(record, []byte(strings.Join(ran, "\n")+"\n"), 0o644); err != nil {
			return err
		}
	}
	if len(failed) != 0 {
		slices.Sort(failed)
		return fmt.Errorf("%d of %d tests failed:\n  %s", len(failed), len(mine), strings.Join(failed, "\n  "))
	}
	return nil
}

func runUnit(u unit, b binary, timeout time.Duration) (status string, out []byte) {
	cmd := exec.Command(b.path, "-test.run="+u.pattern(), "-test.v", "-test.paniconexit0", "-test.timeout="+timeout.String())
	cmd.Dir = b.dir
	out, err := cmd.CombinedOutput()
	status = result(u.test, string(out))
	if err != nil {
		return "FAIL", append(out, err.Error()...)
	}
	return status, out
}

// result reads the outcome of one test from verbose output. A pattern that
// matches nothing exits successfully, so a missing result is a failure.
func result(test, out string) string {
	line := regexp.MustCompile(`(?m)^\s*--- (PASS|FAIL|SKIP): ` + regexp.QuoteMeta(test) + ` \(`)
	if m := line.FindStringSubmatch(out); m != nil {
		return m[1]
	}
	return "MISSING"
}

// discover compiles every test package and lists its tests.
func discover(tests build) (units []unit, binaries map[string]binary, cleanup func(), err error) {
	tmp, err := os.MkdirTemp("", "citest")
	if err != nil {
		return nil, nil, nil, err
	}
	cleanup = func() { os.RemoveAll(tmp) }
	defer func() {
		if err != nil {
			cleanup()
		}
	}()
	// go test vets what it compiles, but go test -c does not.
	packages := tests.packages
	if len(packages) == 0 {
		packages = []string{"./..."}
	}
	flags := []string{"-tags=" + tests.tags, "-race=" + strconv.FormatBool(tests.race)}
	if _, err := command("go", slices.Concat([]string{"vet"}, flags, packages)...); err != nil {
		return nil, nil, nil, err
	}
	list, err := command("go", slices.Concat([]string{"list"}, flags, []string{"-f",
		"{{if or .TestGoFiles .XTestGoFiles}}{{.ImportPath}}\t{{.Dir}}{{end}}"}, packages)...)
	if err != nil {
		return nil, nil, nil, err
	}
	binaries = make(map[string]binary)
	for i, line := range strings.Split(strings.TrimSpace(list), "\n") {
		pkg, dir, ok := strings.Cut(line, "\t")
		if !ok {
			return nil, nil, nil, fmt.Errorf("unexpected go list output %q", line)
		}
		b := binary{filepath.Join(tmp, strconv.Itoa(i)+".test"), dir}
		if _, err := command("go", slices.Concat([]string{"test", "-c", "-o", b.path}, flags, []string{pkg})...); err != nil {
			return nil, nil, nil, err
		}
		cmd := exec.Command(b.path, "-test.list=.")
		cmd.Dir = dir
		names, err := cmd.CombinedOutput()
		if err != nil {
			return nil, nil, nil, fmt.Errorf("list tests in %s: %w\n%s", pkg, err, names)
		}
		binaries[pkg] = b
		found, err := unitsIn(pkg, string(names))
		if err != nil {
			return nil, nil, nil, err
		}
		units = append(units, found...)
	}
	return units, binaries, cleanup, nil
}

// unitsIn turns -test.list output into units.
func unitsIn(pkg, names string) ([]unit, error) {
	var units []unit
	for _, name := range strings.Fields(names) {
		switch {
		case name == conformanceTest && strings.HasSuffix(pkg, "/cmd/vergo"):
			suites, err := filepath.Glob(conformanceSuites)
			if err != nil {
				return nil, err
			}
			if len(suites) == 0 {
				return nil, fmt.Errorf("no conformance suites match %s, run citest from the repository root", conformanceSuites)
			}
			for _, suite := range suites {
				units = append(units, unit{pkg, name + "/" + filepath.Base(filepath.Dir(suite))})
			}
		case strings.HasPrefix(name, "Test"), strings.HasPrefix(name, "Example"), strings.HasPrefix(name, "Fuzz"):
			units = append(units, unit{pkg, name})
		}
	}
	return units, nil
}

// without returns the units that are not in others.
func without(units, others []unit) []unit {
	return slices.DeleteFunc(slices.Clone(units), func(u unit) bool { return slices.Contains(others, u) })
}

// split assigns every unit to one shard, the longest first and each to the
// shard with the least work. The result depends only on its arguments, so
// separate runners agree on it.
func split(units []unit, seconds map[string]int, count int) [][]unit {
	weight := func(u unit) int { return max(1, seconds[path.Base(u.pkg)+" "+u.test]) }
	order := slices.Clone(units)
	slices.SortFunc(order, func(a, b unit) int {
		if d := weight(b) - weight(a); d != 0 {
			return d
		}
		return strings.Compare(a.String(), b.String())
	})
	shards := make([][]unit, count)
	load := make([]int, count)
	for _, u := range order {
		least := 0
		for i := range load {
			if load[i] < load[least] {
				least = i
			}
		}
		shards[least] = append(shards[least], u)
		load[least] += weight(u)
	}
	return shards
}

// parseSeconds reads "package test seconds" lines, which must be sorted.
func parseSeconds(text string) (map[string]int, error) {
	seconds := make(map[string]int)
	last := ""
	for line := range strings.Lines(text) {
		line = strings.TrimSpace(line)
		if line == "" || strings.HasPrefix(line, "#") {
			continue
		}
		words := strings.Fields(line)
		if len(words) != 3 {
			return nil, fmt.Errorf("seconds.txt: invalid line %q", line)
		}
		value, err := strconv.Atoi(words[2])
		if err != nil {
			return nil, fmt.Errorf("seconds.txt: invalid line %q", line)
		}
		name := words[0] + " " + words[1]
		if name <= last {
			return nil, fmt.Errorf("seconds.txt: %q must come before %q, and only once", name, last)
		}
		seconds[name], last = value, name
	}
	return seconds, nil
}

// rememberLean puts internal/leancache in front of Lean in PATH. The returned
// function reports how much it helped.
func rememberLean(dir string) (cleanup func(), err error) {
	dir, err = filepath.Abs(dir)
	if err != nil {
		return nil, err
	}
	lean, err := exec.LookPath("lean")
	if err != nil {
		return nil, err
	}
	// Go straight to the toolchain if this is elan's launcher.
	if elan, err := exec.LookPath("elan"); err == nil {
		out, err := command(elan, "which", "lean")
		if err != nil {
			return nil, err
		}
		lean = strings.TrimSpace(out)
	}
	version, err := command(lean, "--version")
	if err != nil {
		return nil, err
	}
	bin, err := os.MkdirTemp("", "citest-lean")
	if err != nil {
		return nil, err
	}
	if _, err := command("go", "build", "-o", filepath.Join(bin, "lean"), "./internal/leancache"); err != nil {
		os.RemoveAll(bin)
		return nil, err
	}
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return nil, err
	}
	for name, value := range map[string]string{
		"VERGO_LEANCACHE_LEAN":    lean,
		"VERGO_LEANCACHE_VERSION": version,
		"VERGO_LEANCACHE_DIR":     dir,
		"PATH":                    bin + string(os.PathListSeparator) + os.Getenv("PATH"),
	} {
		if err := os.Setenv(name, value); err != nil {
			return nil, err
		}
	}
	return func() {
		os.RemoveAll(bin)
		log, _ := os.ReadFile(filepath.Join(dir, "log"))
		fmt.Println(leanSummary(string(log)))
	}, nil
}

// leanSummary counts the lines "outcome seconds" that leancache logs.
func leanSummary(log string) string {
	count, seconds := map[string]int{}, map[string]float64{}
	for line := range strings.Lines(log) {
		outcome, text, _ := strings.Cut(strings.TrimSpace(line), " ")
		if n, err := strconv.ParseFloat(text, 64); err == nil {
			count[outcome]++
			seconds[outcome] += n
		}
	}
	return fmt.Sprintf("Lean checked %d modules in %.0f process minutes and reused %d results",
		count["checked"], seconds["checked"]/60, count["reused"])
}

func checkRecords(tags string, files []string) error {
	units, _, cleanup, err := discover(build{tags: tags})
	if err != nil {
		return err
	}
	cleanup()
	var ran []string
	for _, file := range files {
		data, err := os.ReadFile(file)
		if err != nil {
			return err
		}
		ran = append(ran, strings.Split(strings.TrimSpace(string(data)), "\n")...)
	}
	if err := compare(units, ran); err != nil {
		return err
	}
	fmt.Printf("%d tests each ran once across %d shards\n", len(units), len(files))
	return nil
}

// compare requires ran to name every unit exactly once and nothing else.
func compare(units []unit, ran []string) error {
	times := make(map[string]int)
	for _, name := range ran {
		times[name]++
	}
	var problems []error
	for _, u := range units {
		if n := times[u.String()]; n != 1 {
			problems = append(problems, fmt.Errorf("%s ran %d times", u, n))
		}
		delete(times, u.String())
	}
	for name := range times {
		problems = append(problems, fmt.Errorf("%q ran but is not in the test suite", name))
	}
	return errors.Join(problems...)
}

func command(name string, args ...string) (string, error) {
	cmd := exec.Command(name, args...)
	var stderr strings.Builder
	cmd.Stderr = &stderr
	out, err := cmd.Output()
	if err != nil {
		return "", fmt.Errorf("%s: %w\n%s%s", strings.Join(cmd.Args, " "), err, out, stderr.String())
	}
	return string(out), nil
}
