// Command modbench scans a pinned set of popular Go modules and estimates how
// many of their functions each compiler improvement would unlock.
//
//	go run ./internal/modbench            # print the report
//	go run ./internal/modbench -write     # rewrite docs/module-coverage.md
//	go run ./internal/modbench -json DIR  # also save each module's scan
//	go run ./internal/modbench -since v0.4.1  # compare scan times
//
// With -since it only times the modules in testdata/modules/scan-time.yaml, with
// that version of Vergo and with the current code. It fails if one takes clearly
// longer now.
//
// It downloads modules through the Go module proxy. CI runs it on main after a
// merge, not on pull requests. Scanning type checks the modules but never runs
// their code.
package main

import (
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"sync"

	"github.com/nickethier/vergo/internal/core"
	"go.yaml.in/yaml/v3"
)

const (
	pinFile    = "testdata/modules/modules.yaml"
	reportFile = "docs/module-coverage.md"
)

// module is one pinned module.
type module struct {
	Path    string `yaml:"path"`
	Version string `yaml:"version"`
	Sum     string `yaml:"sum"`
	About   string `yaml:"about"`
	Slower  string `yaml:"slower"` // why scanning it may take longer, see since.go
}

func main() {
	write := flag.Bool("write", false, "rewrite "+reportFile)
	jsonDir := flag.String("json", "", "save each module's scan report in this directory")
	jobs := flag.Int("j", min(3, runtime.NumCPU()), "modules to scan at once")
	since := flag.String("since", "", "only compare scan times with this version, such as a release tag")
	flag.Parse()
	var err error
	switch {
	case *since == "":
		err = run(*write, *jsonDir, max(1, *jobs))
	case *write || *jsonDir != "":
		err = errors.New("-since only compares times, so it excludes -write and -json")
	default:
		err = compareSince(*since)
	}
	if err != nil {
		fmt.Fprintln(os.Stderr, "modbench:", err)
		os.Exit(1)
	}
}

func run(write bool, jsonDir string, jobs int) error {
	pins, err := readPins(pinFile)
	if err != nil {
		return fmt.Errorf("run modbench from the repository root: %w", err)
	}
	if err := fixBuildContext(); err != nil {
		return err
	}
	work, err := os.MkdirTemp("", "vergo-modbench-*")
	if err != nil {
		return err
	}
	defer os.RemoveAll(work)

	results := make([]moduleResult, len(pins))
	errs := make([]error, len(pins))
	slots := make(chan struct{}, jobs)
	var wg sync.WaitGroup
	for i, m := range pins {
		wg.Go(func() {
			slots <- struct{}{}
			defer func() { <-slots }()
			report, err := scan(m, filepath.Join(work, fmt.Sprint(i)))
			if err != nil {
				errs[i] = fmt.Errorf("%s@%s: %w", m.Path, m.Version, err)
				return
			}
			results[i] = summarize(m, report)
			fmt.Fprintf(os.Stderr, "%s@%s: %d of %d\n", m.Path, m.Version, report.Stats.Candidates, report.Stats.Candidates+report.Stats.Blocked)
			if jsonDir != "" {
				errs[i] = saveJSON(jsonDir, m, report)
			}
		})
	}
	wg.Wait()
	if err := errors.Join(errs...); err != nil {
		return err
	}
	page := render(results, goVersion())
	if write {
		return os.WriteFile(reportFile, []byte(page), 0o644)
	}
	_, err = os.Stdout.WriteString(page)
	return err
}

// fixBuildContext makes the numbers independent of the host.
func fixBuildContext() error {
	for name, value := range map[string]string{
		"GOOS": "linux", "GOARCH": "amd64", "CGO_ENABLED": "0", "GOWORK": "off", "GOFLAGS": "", "GO111MODULE": "on",
	} {
		if err := os.Setenv(name, value); err != nil {
			return err
		}
	}
	return nil
}

func readPins(name string) ([]module, error) {
	data, err := os.ReadFile(name)
	if err != nil {
		return nil, err
	}
	var file struct {
		Modules []module `yaml:"modules"`
	}
	if err := yaml.Unmarshal(data, &file); err != nil {
		return nil, fmt.Errorf("%s: %w", name, err)
	}
	seen := map[string]bool{}
	for _, m := range file.Modules {
		if m.Path == "" || m.Version == "" || !strings.HasPrefix(m.Sum, "h1:") || seen[m.Path] {
			return nil, fmt.Errorf("%s: missing version or sum, or repeated module, at %q", name, m.Path)
		}
		seen[m.Path] = true
	}
	if len(file.Modules) == 0 {
		return nil, fmt.Errorf("%s: no modules", name)
	}
	return file.Modules, nil
}

func scan(m module, dir string) (core.DiscoveryReport, error) {
	if err := download(m, dir); err != nil {
		return core.DiscoveryReport{}, err
	}
	return core.DiscoverWith(dir, core.DiscoverOptions{Blockers: true}, "./...")
}

// download gets one module, checks it against its pin and makes a writable copy
// in dir. The module cache is read-only, and some old modules have no go.mod.
func download(m module, dir string) error {
	cmd := exec.Command("go", "mod", "download", "-json", m.Path+"@"+m.Version)
	cmd.Dir = os.TempDir()
	out, runErr := cmd.Output()
	var got struct{ Dir, Sum, Error string }
	if err := json.Unmarshal(out, &got); err != nil {
		return errors.Join(runErr, err)
	}
	if got.Error != "" {
		return errors.New(got.Error)
	}
	if got.Sum != m.Sum {
		return fmt.Errorf("checksum %s does not match the pinned %s", got.Sum, m.Sum)
	}
	if err := copyTree(dir, got.Dir); err != nil {
		return err
	}
	mod := filepath.Join(dir, "go.mod")
	if _, err := os.Stat(mod); os.IsNotExist(err) {
		if err := os.WriteFile(mod, []byte("module "+m.Path+"\n"), 0o644); err != nil {
			return err
		}
	}
	return nil
}

func copyTree(dst, src string) error {
	return filepath.WalkDir(src, func(name string, entry os.DirEntry, err error) error {
		if err != nil {
			return err
		}
		rel, err := filepath.Rel(src, name)
		if err != nil {
			return err
		}
		target := filepath.Join(dst, rel)
		if entry.IsDir() {
			return os.MkdirAll(target, 0o755)
		}
		data, err := os.ReadFile(name)
		if err != nil {
			return err
		}
		return os.WriteFile(target, data, 0o644)
	})
}

func saveJSON(dir string, m module, report core.DiscoveryReport) error {
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return err
	}
	data, err := json.MarshalIndent(report, "", "  ")
	if err != nil {
		return err
	}
	return os.WriteFile(filepath.Join(dir, strings.ReplaceAll(m.Path, "/", "_")+".json"), data, 0o644)
}

func goVersion() string {
	out, err := exec.Command("go", "env", "GOVERSION").Output()
	if err != nil {
		return runtime.Version()
	}
	return strings.TrimSpace(string(out))
}
