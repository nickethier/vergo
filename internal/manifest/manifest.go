// Package manifest defines the versioned, module-relative verification plan.
package manifest

import (
	"bytes"
	"errors"
	"fmt"
	"go/token"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"

	"github.com/nickethier/vergo/internal/selector"

	"go.yaml.in/yaml/v3"
)

const Filename = "vergo.yaml"

type File struct {
	original []byte

	Version   int      `yaml:"version" json:"version"`
	Platforms []string `yaml:"platforms,omitempty" json:"platforms"`
	Targets   []Target `yaml:"targets" json:"targets"`
}

type Target struct {
	Name         string   `yaml:"name" json:"name"`
	Engine       string   `yaml:"engine,omitempty" json:"engine"`
	Package      string   `yaml:"package" json:"package"`
	Func         string   `yaml:"func,omitempty" json:"func,omitempty"`
	Machine      []string `yaml:"machine,omitempty" json:"machine,omitempty"`
	Profile      string   `yaml:"profile,omitempty" json:"profile"`
	Spec         string   `yaml:"spec,omitempty" json:"spec,omitempty"`
	Contract     string   `yaml:"contract,omitempty" json:"contract,omitempty"`
	Proof        string   `yaml:"proof" json:"proof"`
	HelperProofs []string `yaml:"helper_proofs,omitempty" json:"helper_proofs,omitempty"`
}

var id = regexp.MustCompile(`^[a-zA-Z0-9][a-zA-Z0-9._-]*$`)
var platform = regexp.MustCompile(`^[a-z0-9]+/[a-z0-9]+$`)

func methodSelector(s string) bool {
	a, b, ok := strings.Cut(s, ".")
	return token.IsIdentifier(a) && a != "_" && ok && token.IsIdentifier(b) && b != "_"
}

func local(s string) bool {
	return s != "." && !strings.ContainsAny(s, "\\\x00\r\n") && filepath.IsLocal(s) && filepath.ToSlash(filepath.Clean(s)) == s
}

func Validate(f *File) error {
	if f.Version != 1 {
		return fmt.Errorf("expected manifest version 1, got %d", f.Version)
	}
	if f.Platforms != nil && len(f.Platforms) == 0 {
		return errors.New("platforms cannot be empty")
	}
	platforms := map[string]bool{}
	for _, p := range f.Platforms {
		if !platform.MatchString(p) || platforms[p] {
			return fmt.Errorf("invalid or duplicate platform %q (expected GOOS/GOARCH)", p)
		}
		platforms[p] = true
	}
	names := map[string]bool{}
	for _, t := range f.Targets {
		if !id.MatchString(t.Name) || names[t.Name] {
			return fmt.Errorf("invalid or duplicate target name %q", t.Name)
		}
		names[t.Name] = true
		if err := t.validate(); err != nil {
			return fmt.Errorf("target %q: %w", t.Name, err)
		}
	}
	return nil
}

func (t Target) validate() error {
	if t.Engine != "" && t.Engine != "lean" {
		return fmt.Errorf("unsupported engine %q", t.Engine)
	}
	pkg := strings.TrimPrefix(t.Package, "./")
	if t.Package != "." && (!local(pkg) || strings.Contains(pkg, "...") || strings.HasPrefix(pkg, "-") || strings.ContainsAny(pkg, " =\t@")) {
		return fmt.Errorf("expected one package, got %q", t.Package)
	}
	if (t.Func == "") == (len(t.Machine) == 0) {
		return errors.New("select exactly one of func or machine")
	}
	if _, _, valid := selector.Parse(t.Func); t.Func != "" && !valid && !methodSelector(t.Func) {
		return fmt.Errorf("invalid func %q", t.Func)
	}
	seen := map[string]bool{}
	for _, m := range t.Machine {
		if !methodSelector(m) || seen[m] {
			return fmt.Errorf("invalid or repeated method %q", m)
		}
		seen[m] = true
	}
	if t.Proof != "" && t.Proof == t.Contract {
		return errors.New("contract and proof must use different files")
	}
	if !local(t.Proof) {
		return errors.New("proof must be a module-relative file")
	}
	if len(t.Machine) > 0 && t.Profile != "" && t.Profile != "auto" {
		return errors.New("machine requires auto profile")
	}
	switch t.Profile {
	case "", "auto", "scalar", "byte-loop":
		if !local(t.Contract) || t.Spec != "" || len(t.HelperProofs) != 0 {
			return errors.New("supply a module-relative contract and no spec or helper_proofs")
		}
		if (t.Profile == "" || t.Profile == "auto") && !strings.HasSuffix(t.Contract, ".lean") {
			return errors.New("auto requires a .lean contract")
		}
	case "ordered", "scan", "mutable":
		if t.Spec == "" || t.Contract != "" {
			return errors.New("supply a built-in spec and no contract")
		}
	case "move", "sequence", "lower-bound", "slice-index":
		if t.Spec != "" || t.Contract != "" {
			return errors.New("profile already supplies the contract")
		}
	default:
		return fmt.Errorf("unknown profile %q", t.Profile)
	}
	for _, h := range t.HelperProofs {
		k, p, ok := strings.Cut(h, "=")
		if !ok {
			p = k
		}
		if !local(p) || (ok && !id.MatchString(k)) {
			return fmt.Errorf("invalid helper proof %q", h)
		}
	}
	return nil
}

func Load(root string) (*File, error) {
	p := filepath.Join(root, Filename)
	info, err := os.Lstat(p)
	if err != nil {
		return nil, fmt.Errorf("read %s: %w", Filename, err)
	}
	if !info.Mode().IsRegular() {
		return nil, fmt.Errorf("%s must be a regular file", Filename)
	}
	raw, err := os.ReadFile(p)
	if err != nil {
		return nil, err
	}
	d := yaml.NewDecoder(bytes.NewReader(raw))
	d.KnownFields(true)
	var f File
	if err := d.Decode(&f); err != nil {
		return nil, fmt.Errorf("%s: %w", Filename, err)
	}
	if err := d.Decode(new(any)); err != io.EOF {
		return nil, errors.New("expected one YAML document")
	}
	if err := Validate(&f); err != nil {
		return nil, err
	}
	var doc yaml.Node
	if err := yaml.Unmarshal(raw, &doc); err != nil {
		return nil, err
	}
	for i, k := range doc.Content[0].Content {
		if i%2 == 0 && k.Value == "platforms" && f.Platforms == nil {
			return nil, errors.New("platforms cannot be null")
		}
	}
	if f.Platforms == nil {
		cmd := exec.Command("go", "env", "GOOS", "GOARCH")
		cmd.Dir = root
		b, err := cmd.Output()
		if err != nil {
			return nil, fmt.Errorf("go env: %w", err)
		}
		f.Platforms = []string{strings.Join(strings.Fields(string(b)), "/")}
	}
	for i := range f.Targets {
		t := &f.Targets[i]
		if t.Engine == "" {
			t.Engine = "lean"
		}
		if t.Profile == "" {
			t.Profile = "auto"
		}
	}
	f.original = raw
	return &f, Validate(&f)
}

// Init uses exclusive creation so a second invocation never clobbers user files.
func Init(root string) error {
	p := filepath.Join(root, Filename)
	out, err := os.OpenFile(p, os.O_CREATE|os.O_EXCL|os.O_WRONLY, 0644)
	if err != nil {
		return err
	}
	_, err = out.WriteString("version: 1\ntargets: []\n")
	return errors.Join(err, out.Close())
}

// Preserve comments and omitted host defaults when add appends a target.
func appendYAML(f *File) ([]byte, error) {
	n := len(f.Targets) - 1
	if n < 0 || len(f.original) == 0 {
		return nil, errors.New("append requires a loaded manifest and a new target")
	}
	var doc, item yaml.Node
	if err := yaml.Unmarshal(f.original, &doc); err != nil {
		return nil, err
	}
	if err := item.Encode(f.Targets[n]); err != nil {
		return nil, err
	}
	m := doc.Content[0]
	for i, k := range m.Content {
		if i%2 != 0 || k.Value != "targets" {
			continue
		}
		seq := m.Content[i+1]
		if seq.Kind != yaml.SequenceNode || len(seq.Content) != n {
			return nil, errors.New("expected a targets list")
		}
		seq.Style = 0
		seq.Content = append(seq.Content, &item)
		return yaml.Marshal(&doc)
	}
	if n > 0 {
		return nil, errors.New("cannot append to inherited targets")
	}
	m.Content = append(m.Content, &yaml.Node{Kind: yaml.ScalarNode, Value: "targets"}, &yaml.Node{Kind: yaml.SequenceNode, Content: []*yaml.Node{&item}})
	return yaml.Marshal(&doc)
}

// SaveAppend atomically installs the single new target appended after Load.
func SaveAppend(root string, f *File) error {
	if err := Validate(f); err != nil {
		return err
	}
	p := filepath.Join(root, Filename)
	info, err := os.Lstat(p)
	if err != nil {
		return err
	}
	if !info.Mode().IsRegular() {
		return fmt.Errorf("%s must be a regular file", Filename)
	}
	mode := info.Mode().Perm()
	raw, err := appendYAML(f)
	if err != nil {
		return err
	}
	tmp, err := os.CreateTemp(root, ".vergo-*.yaml")
	if err != nil {
		return err
	}
	defer os.Remove(tmp.Name())
	if err := tmp.Chmod(mode); err != nil {
		tmp.Close()
		return err
	}
	_, err = tmp.Write(raw)
	if err = errors.Join(err, tmp.Close()); err != nil {
		return err
	}
	current, err := os.ReadFile(p)
	if err != nil {
		return err
	}
	if !bytes.Equal(current, f.original) {
		return errors.New("manifest changed during add, retry")
	}
	return os.Rename(tmp.Name(), p)
}
