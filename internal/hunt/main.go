// Command hunt looks for models that differ from compiled Go.
package main

import (
	"flag"
	"fmt"
	"os"
	"path/filepath"
	"runtime"
)

func main() {
	dir := flag.String("dir", "", "compare the functions of this package")
	keep := flag.Bool("keep", false, "keep the generated files")
	jobs := flag.Int("j", runtime.NumCPU(), "Lean processes at once")
	inputs := flag.Int("inputs", 24, "calls of each function, a third of them in Lean")
	seed := flag.Uint64("seed", 1, "seed of the inputs and of the generated code")
	flag.Parse()
	h := hunt{inputs: *inputs, leanInputs: (*inputs + 2) / 3, jobs: *jobs, seed: *seed, keep: *keep}
	ms, err := h.compare(*dir)
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(2)
	}
	h.report(ms)
}

type hunt struct {
	inputs, leanInputs, jobs int
	seed                     uint64
	keep                     bool // the directory with the generated files
}

// compare checks every function of a copy of the package on both word sizes.
func (h hunt) compare(src string) ([]*model, error) {
	dir, err := os.MkdirTemp("", "vergo-hunt-")
	if err != nil {
		return nil, err
	}
	if h.keep {
		fmt.Fprintln(os.Stderr, "files are in", dir)
	} else {
		defer os.RemoveAll(dir)
	}
	if err := os.CopyFS(dir, os.DirFS(src)); err != nil {
		return nil, err
	}
	library, err := leanLibrary()
	if err != nil {
		return nil, err
	}
	for k, v := range map[string]string{"GOOS": "linux", "CGO_ENABLED": "0", "GOWORK": "off", "GOFLAGS": ""} {
		os.Setenv(k, v)
	}
	var all []*model
	for _, arch := range []string{"amd64", "386"} {
		os.Setenv("GOARCH", arch)
		for _, name := range []string{driverFile, rulesFile} {
			if err := os.Remove(filepath.Join(dir, name)); err != nil && !os.IsNotExist(err) {
				return nil, err
			}
		}
		pkg, fs, err := functions(dir)
		if err != nil {
			return nil, err
		}
		if err := writeDriver(dir, pkg, fs, h.inputs, h.seed); err != nil {
			return nil, err
		}
		calls, err := runNative(dir)
		if err != nil {
			return nil, err
		}
		// The rules replace the driver, which Vergo need not read.
		if err := os.Remove(filepath.Join(dir, driverFile)); err != nil {
			return nil, err
		}
		if err := os.WriteFile(filepath.Join(dir, rulesFile), []byte(ruleSource(pkg, fs)), 0o600); err != nil {
			return nil, err
		}
		ms, err := loadModels(dir, fs)
		if err != nil {
			return nil, err
		}
		byFunction := make(map[*function][]call)
		for _, c := range calls {
			byFunction[&fs[c.F]] = append(byFunction[&fs[c.F]], c)
		}
		var probes []probe
		for _, m := range ms {
			for i, p := range m.probes(byFunction[m.function]) {
				checkEval(p)
				if q, ok := leanProbe(p); ok && i < h.leanInputs {
					probes = append(probes, q)
				}
			}
		}
		if len(probes) != 0 {
			if err := checkLean(library, dir, h.jobs, probes); err != nil {
				return nil, err
			}
		}
		all = append(all, ms...)
	}
	return all, nil
}

func (h hunt) report(ms []*model) {
	for _, m := range ms {
		switch {
		case m.refused != "":
			fmt.Printf("refused  %s/%s %s: %s\n", m.platform, m.route, m.function.Name, m.refused)
		case len(m.wrong) != 0:
			fmt.Printf("WRONG    %s/%s %s: %d calls\n", m.platform, m.route, m.function.Name, len(m.wrong))
			for _, w := range m.wrong[:min(3, len(m.wrong))] {
				fmt.Printf("  %s: args %v: got %s, want %s\n", w.by, w.call.Args, w.got, w.want)
			}
		default:
			fmt.Printf("equal    %s/%s %s: %v, %d endless %s\n", m.platform, m.route, m.function.Name, m.equal, m.endless, m.leanError)
		}
	}
}
