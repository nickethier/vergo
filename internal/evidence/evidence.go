// Package evidence fingerprints selected Go source inputs. It does not attest
// the compiler binary, native system headers, libraries or the produced binary.
// The caller must keep the source tree stable throughout extraction and hashing.
package evidence

import (
	"bytes"
	"crypto/sha256"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"

	"github.com/nickethier/vergo/internal/gotarget"
)

type Manifest struct {
	Version                 int
	GOOS, GOARCH, GoVersion string
	GOWORK                  string // none, off, or active (paths are never emitted)
	GOFLAGS                 string // digest only, as flags may include secrets
	BuildContext            string // digest of architecture options, CGO_ENABLED and GOEXPERIMENT
	Targets                 []string
	Packages                []Package
	Files                   map[string]string // portable logical name -> SHA-256
	Digest                  string            `json:",omitempty"`
}

type Package struct {
	ImportPath string
	Module     string // original module path and version, even for local replacements
	Imports    []string
}

// Fields consumed from go list. Keep physical paths outside the public manifest.
type module struct {
	Path, Version, GoMod, Dir string
	Replace                   *module
}
type listed struct {
	Name, Dir, ImportPath, ForTest                                      string
	DepOnly                                                             bool
	Imports                                                             []string
	Module                                                              *module
	GoFiles, CgoFiles, CFiles, CXXFiles, MFiles, HFiles, FFiles, SFiles []string
	SwigFiles, SwigCXXFiles, SysoFiles, EmbedFiles                      []string
	TestGoFiles, XTestGoFiles, TestEmbedFiles, XTestEmbedFiles          []string
}

func digest(b []byte) string { return fmt.Sprintf("%x", sha256.Sum256(b)) }

// notInWorkspace matches what Go says about a package of a module that go.work
// does not list. The words differ with the place of the package.
var notInWorkspace = regexp.MustCompile(`workspace modules listed in go\.work|go\.work file|main modules? \(.*\) (does|do) not contain package`)

func run(platform gotarget.Platform, dir string, args ...string) ([]byte, error) {
	cmd := exec.Command("go", args...)
	cmd.Env = platform.Environ()
	cmd.Dir = dir
	b, err := cmd.Output()
	if err != nil {
		// stderr may contain local paths or GOFLAGS values, so only name its cause.
		var exit *exec.ExitError
		if errors.As(err, &exit) && notInWorkspace.Match(exit.Stderr) {
			return nil, errors.New("evidence: this module is not part of the go.work file that applies here. Add it with `go work use .`, or run the command with GOWORK=off")
		}
		return nil, fmt.Errorf("evidence: go %s failed (%v). Run `go %s` with the package to see why", args[0], err, args[0])
	}
	return b, nil
}

// Collect enumerates the active, non-test package graph on every invocation.
// Pattern is a Go package pattern interpreted relative to dir. Empty selects ".".
func Collect(dir, pattern string) (Manifest, error) {
	return CollectFor(dir, pattern, "")
}

// CollectFor fingerprints the package graph built for platform.
func CollectFor(dir, pattern string, platform gotarget.Platform) (Manifest, error) {
	return collect(dir, pattern, false, false, platform)
}

// CollectTest enumerates the active package graph including test files and
// transitive test-only dependencies under the same build flags (including
// -race when race is true) used to run go test.
func CollectTest(dir, pattern string, race bool) (Manifest, error) {
	return CollectTestFor(dir, pattern, race, "")
}

// CollectTestFor fingerprints the test graph built for platform.
func CollectTestFor(dir, pattern string, race bool, platform gotarget.Platform) (Manifest, error) {
	return collect(dir, pattern, true, race, platform)
}

func collect(dir, pattern string, includeTests, race bool, platform gotarget.Platform) (Manifest, error) {
	if pattern == "" {
		pattern = "."
	}
	if strings.HasPrefix(pattern, "-") || strings.HasSuffix(pattern, ".go") {
		return Manifest{}, errors.New("evidence: expected a package pattern")
	}
	raw, err := run(platform, dir, "env", "-json", "GOOS", "GOARCH", "GOVERSION", "GOWORK", "GOFLAGS",
		"GO386", "GOAMD64", "GOARM", "GOARM64", "GOPPC64", "GOMIPS", "GOMIPS64", "GORISCV64", "GOWASM", "GOEXPERIMENT", "CGO_ENABLED")
	if err != nil {
		return Manifest{}, err
	}
	var env map[string]string
	if err = json.Unmarshal(raw, &env); err != nil {
		return Manifest{}, err
	}
	if strings.Contains(env["GOFLAGS"], "-overlay") || strings.Contains(env["GOFLAGS"], "-modfile") {
		return Manifest{}, errors.New("evidence: alternate source overlays and module files are unsupported")
	}
	m := Manifest{Version: 1, GOOS: env["GOOS"], GOARCH: env["GOARCH"], GoVersion: env["GOVERSION"],
		GOFLAGS: digest([]byte(env["GOFLAGS"])), Files: make(map[string]string)}
	work := env["GOWORK"]
	delete(env, "GOWORK")
	delete(env, "GOFLAGS")
	if includeTests {
		env["TEST"] = "true"
		env["RACE"] = strconv.FormatBool(race)
	}
	context, err := json.Marshal(env)
	if err != nil {
		return Manifest{}, err
	}
	m.BuildContext = digest(context)
	listArgs := []string{"list"}
	if includeTests {
		listArgs = append(listArgs, "-test")
		if race {
			listArgs = append(listArgs, "-race")
		}
	}
	listArgs = append(listArgs, "-deps", "-json", pattern)
	raw, err = run(platform, dir, listArgs...)
	if err != nil {
		return Manifest{}, err
	}
	switch work {
	case "":
		m.GOWORK = "none"
	case "off":
		m.GOWORK = "off"
	default:
		m.GOWORK = "active"
		if err = m.add("workspace/go.work", work, false); err != nil {
			return Manifest{}, err
		}
		if err = m.add("workspace/go.work.sum", work+".sum", true); err != nil {
			return Manifest{}, err
		}
	}
	dec := json.NewDecoder(bytes.NewReader(raw))
	modules := map[string]bool{}
	for {
		var p listed
		err = dec.Decode(&p)
		if err == io.EOF {
			break
		}
		if err != nil {
			return Manifest{}, err
		}
		if includeTests && p.Name == "main" && strings.HasSuffix(p.ImportPath, ".test") {
			// Skip the synthetic go-build _testmain.go wrapper whose generated file
			// lives in GOCACHE; all real test and dependency packages are kept.
			continue
		}
		if p.ImportPath == "" || strings.HasPrefix(p.ImportPath, "_/") || filepath.IsAbs(p.ImportPath) {
			return Manifest{}, errors.New("evidence: import path is not portable")
		}
		if !p.DepOnly && (!includeTests || p.ForTest == "") {
			m.Targets = append(m.Targets, p.ImportPath)
		}
		sort.Strings(p.Imports)
		entry := Package{ImportPath: p.ImportPath, Imports: p.Imports}
		if mod := p.Module; mod != nil {
			id := mod.Path
			if mod.Version != "" {
				id += "@" + mod.Version
			}
			entry.Module = id
			if mod.Replace != nil {
				mod = mod.Replace
			}
			if !modules[id] && mod.GoMod != "" {
				if err = m.add("module/"+id+"/go.mod", mod.GoMod, false); err != nil {
					return Manifest{}, err
				}
				if mod.Dir != "" {
					if err = m.add("module/"+id+"/go.sum", filepath.Join(mod.Dir, "go.sum"), true); err != nil {
						return Manifest{}, err
					}
				}
				modules[id] = true
			}
		}
		m.Packages = append(m.Packages, entry)
		groups := [][]string{p.GoFiles, p.CgoFiles, p.CFiles, p.CXXFiles, p.MFiles, p.HFiles, p.FFiles, p.SFiles, p.SwigFiles, p.SwigCXXFiles, p.SysoFiles, p.EmbedFiles}
		if includeTests && !p.DepOnly {
			groups = append(groups, p.TestGoFiles, p.XTestGoFiles, p.TestEmbedFiles, p.XTestEmbedFiles)
		}
		for _, names := range groups {
			for _, name := range names {
				if !filepath.IsLocal(name) {
					return Manifest{}, errors.New("evidence: nonlocal package input")
				}
				key := "package/" + p.ImportPath + "/" + filepath.ToSlash(name)
				if err = m.add(key, filepath.Join(p.Dir, name), false); err != nil {
					return Manifest{}, err
				}
			}
		}
	}
	if len(m.Targets) == 0 {
		return Manifest{}, errors.New("evidence: pattern selected no packages")
	}
	sort.Strings(m.Targets)
	sort.Slice(m.Packages, func(i, j int) bool { return m.Packages[i].ImportPath < m.Packages[j].ImportPath })
	m.Digest, err = m.fingerprint()
	return m, err
}

// Matches checks the reported build against an independently collected digest.
// The digest itself is excluded from the hashed JSON, as in Collect.
func (m Manifest) Matches(expected string) bool {
	if m.Digest != expected || expected == "" {
		return false
	}
	sum, err := m.fingerprint()
	return err == nil && sum == expected
}

func (m Manifest) fingerprint() (string, error) {
	m.Digest = ""
	body, err := json.Marshal(m)
	if err != nil {
		return "", err
	}
	return digest(body), nil
}

func (m *Manifest) add(key, path string, optional bool) error {
	f, err := os.Open(path)
	if optional && errors.Is(err, os.ErrNotExist) {
		return nil
	}
	if err != nil {
		return fmt.Errorf("evidence: cannot open %s", key)
	}
	defer f.Close()
	h := sha256.New()
	if _, err = io.Copy(h, f); err != nil {
		return fmt.Errorf("evidence: cannot read %s", key)
	}
	m.Files[key] = fmt.Sprintf("%x", h.Sum(nil))
	return nil
}
