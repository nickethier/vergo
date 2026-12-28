// Command hunt looks for models that differ from compiled Go.
//
// With -dir it compares the exported functions of a package. Otherwise it
// generates functions from the rules in grammar.txt, removes what Vergo
// refuses, compares the rest, and shrinks each function with a wrong model:
//
//	go run ./internal/hunt -n 200 -seed 1
//	go run ./internal/hunt -time 20m -out found
//
// The exit code is 1 for a wrong model, and 2 if only the tool failed.
package main

import (
	"flag"
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"slices"
)

func main() {
	dir := flag.String("dir", "", "compare the functions of this package")
	all := flag.Bool("all", false, "with -dir, also compare methods and functions that are not exported")
	keep := flag.Bool("keep", false, "keep the generated files")
	jobs := flag.Int("j", runtime.NumCPU(), "Lean processes at once")
	inputs := flag.Int("inputs", 24, "calls of each function, a third of them in Lean")
	seed := flag.Uint64("seed", 1, "seed of the inputs and of the generated code")
	count := flag.Int("n", 200, "functions to generate in a round, without -dir")
	limit := flag.Duration("time", 0, "start new rounds with the next seeds for this long")
	out := flag.String("out", "", "write a report and the wrong functions to this directory")
	withLean := flag.Bool("lean", true, "also run the models in Lean, which takes most of the time")
	flag.Parse()
	h := hunt{inputs: *inputs, jobs: *jobs, seed: *seed, keep: *keep, all: *all}
	if *withLean {
		h.leanInputs = (*inputs + 2) / 3
		if _, err := leanLibrary(); err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(2)
		}
	}
	if *dir == "" {
		s, err := h.search(*count, *limit, *out)
		if err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(2)
		}
		fmt.Print(s.report())
		os.Exit(s.exitCode())
	}
	ms, err := h.compare(*dir)
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(2)
	}
	if h.report(ms) {
		os.Exit(1)
	}
}

type hunt struct {
	inputs, leanInputs, jobs int
	seed                     uint64
	keep                     bool                   // the directory with the generated files
	all                      bool                   // methods and functions that are not exported too
	tamper                   func(*function, *call) // changes what compiled Go did, in tests
}

// compare checks every function of a copy of the package on both word sizes.
func (h hunt) compare(src string) ([]*model, error) {
	dir, err := h.tempDir()
	if err != nil {
		return nil, err
	}
	defer h.remove(dir)
	dir, err = copyModule(dir, src)
	if err != nil {
		return nil, err
	}
	var all []*model
	for _, arch := range platforms {
		setPlatform(arch)
		if h.all {
			if err := writeWrappers(dir); err != nil {
				return nil, err
			}
		}
		ms, err := h.compareOn(dir, arch, comparison{routes: routes, leanOneOf: 1})
		if err != nil {
			return nil, err
		}
		all = append(all, ms...)
	}
	return all, nil
}

var (
	platforms = []string{"amd64", "386"}
	routes    = []string{"direct", "rule"}
)

func (h hunt) tempDir() (string, error) {
	dir, err := os.MkdirTemp("", "vergo-hunt-")
	if err == nil && h.keep {
		fmt.Fprintln(os.Stderr, "files are in", dir)
	}
	return dir, err
}

func (h hunt) remove(dir string) {
	if !h.keep {
		os.RemoveAll(dir)
	}
}

// setPlatform selects the platform for the go command and for Vergo.
func setPlatform(arch string) {
	for k, v := range map[string]string{"GOOS": "linux", "GOARCH": arch, "CGO_ENABLED": "0", "GOWORK": "off", "GOFLAGS": ""} {
		os.Setenv(k, v)
	}
}

// comparison says which models to check and on which calls.
type comparison struct {
	routes []string
	// Lean runs one of so many models, because it takes most of the time.
	leanOneOf int
	inputs    map[string][][]string // arguments by function, instead of random ones
}

// inLean chooses the models that Lean runs. Each function has another platform
// and route.
func (c comparison) inLean(m *model) bool {
	if c.leanOneOf == 0 {
		return false
	}
	n := slices.Index(platforms, m.platform)*len(routes) + slices.Index(routes, m.route)
	return (n+int(nameSeed(m.function.Name)%1024))%c.leanOneOf == 0
}

// compareOn checks every function of the package in a directory on one platform.
// It writes its own files there.
func (h hunt) compareOn(dir, arch string, c comparison) ([]*model, error) {
	setPlatform(arch)
	for _, name := range []string{driverFile, rulesFile} {
		if err := os.Remove(filepath.Join(dir, name)); err != nil && !os.IsNotExist(err) {
			return nil, err
		}
	}
	pkg, fs, err := functions(dir)
	if err != nil {
		return nil, err
	}
	for i := range fs {
		if c.inputs != nil {
			fs[i].Inputs = c.inputs[fs[i].Name]
		} else {
			fs[i].Inputs = fs[i].randomInputs(h.inputs, h.seed)
		}
	}
	if err := writeRules(dir, pkg, fs); err != nil {
		return nil, err
	}
	ms, err := loadModels(dir, fs, c.routes...)
	if err != nil {
		return nil, err
	}
	// Code that Vergo refuses could change files, so it does not run.
	for i := range fs {
		if !slices.ContainsFunc(ms, func(m *model) bool { return m.function == &fs[i] && m.refused == "" }) {
			fs[i].Inputs = nil
		}
	}
	if err := writeDriver(dir, pkg, fs); err != nil {
		return nil, err
	}
	calls, err := runNative(dir)
	if err != nil {
		return nil, err
	}
	byFunction := make(map[*function][]call)
	for _, c := range calls {
		f := &fs[c.F]
		if h.tamper != nil {
			h.tamper(f, &c)
		}
		byFunction[f] = append(byFunction[f], c)
	}
	var probes []probe
	for _, m := range ms {
		for i, p := range m.probes(byFunction[m.function]) {
			if !checkEval(p) || i >= h.leanInputs || !c.inLean(m) {
				continue
			}
			if q, ok := leanProbe(p); ok {
				probes = append(probes, q)
			}
		}
	}
	if len(probes) == 0 {
		return ms, nil
	}
	library, err := leanLibrary()
	if err != nil {
		return nil, err
	}
	return ms, checkLean(library, dir, h.jobs, probes)
}

func writeRules(dir, pkg string, fs []function) error {
	return os.WriteFile(filepath.Join(dir, rulesFile), []byte(ruleSource(pkg, fs)), 0o600)
}

// report prints one line for each model and says whether one is wrong.
func (h hunt) report(ms []*model) (wrong bool) {
	for _, m := range ms {
		switch {
		case m.refused != "":
			fmt.Printf("refused  %s/%s %s: %s\n", m.platform, m.route, m.function.Name, m.refused)
		case len(m.wrong) != 0:
			wrong = true
			fmt.Printf("WRONG    %s/%s %s: %d calls\n", m.platform, m.route, m.function.Name, len(m.wrong))
			for _, w := range m.wrong[:min(3, len(m.wrong))] {
				fmt.Printf("  %s: args %v: got %s, want %s\n", w.by, w.call.Args, w.got, w.want)
			}
		default:
			fmt.Printf("equal    %s/%s %s: %v, %d endless %s\n", m.platform, m.route, m.function.Name, m.equal, m.endless, m.leanError)
		}
	}
	return wrong
}
