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
	"slices"
	"strings"
	"unicode"
	"unicode/utf8"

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
	Package      string   `yaml:"package,omitempty" json:"package"`
	Func         string   `yaml:"func,omitempty" json:"func,omitempty"`
	Machine      []string `yaml:"machine,omitempty" json:"machine,omitempty"`
	Profile      string   `yaml:"profile,omitempty" json:"profile"`
	Spec         string   `yaml:"spec,omitempty" json:"spec,omitempty"`
	Contract     string   `yaml:"contract,omitempty" json:"contract,omitempty"`
	Proof        string   `yaml:"proof,omitempty" json:"proof"`
	HelperProofs []string `yaml:"helper_proofs,omitempty" json:"helper_proofs,omitempty"`
	// Platforms replaces those of the file for this target.
	Platforms []string `yaml:"platforms,omitempty" json:"platforms,omitempty"`

	Module          string   `yaml:"module,omitempty" json:"module,omitempty"`
	Invariant       string   `yaml:"invariant,omitempty" json:"invariant,omitempty"`
	Observations    []string `yaml:"observations,omitempty" json:"observations,omitempty"`
	Mode            string   `yaml:"mode,omitempty" json:"mode,omitempty"`
	Samples         int      `yaml:"samples,omitempty" json:"samples,omitempty"`
	MaxSteps        int      `yaml:"max_steps,omitempty" json:"max_steps,omitempty"`
	BMCMaxSteps     int      `yaml:"bmc_max_steps,omitempty" json:"bmc_max_steps,omitempty"`
	BMCBackend      string   `yaml:"bmc_backend,omitempty" json:"bmc_backend,omitempty"`
	BMCObservations []string `yaml:"bmc_observations,omitempty" json:"bmc_observations,omitempty"`
	Seed            string   `yaml:"seed,omitempty" json:"seed,omitempty"`

	Tests        []string `yaml:"tests,omitempty" json:"tests,omitempty"`
	Race         *bool    `yaml:"race,omitempty" json:"race,omitempty"`
	RequireQuint *bool    `yaml:"require_quint,omitempty" json:"require_quint,omitempty"`
	Links        []string `yaml:"links,omitempty" json:"links,omitempty"`
	Implements   []string `yaml:"implements,omitempty" json:"implements,omitempty"`
	UsesKernel   []string `yaml:"uses_kernel,omitempty" json:"uses_kernel,omitempty"`
}

// LinkedTargets lists all checks that must be fresh. Implements and UsesKernel
// impose additional correspondence checks beyond a plain freshness link.
func (t Target) LinkedTargets() []string {
	return slices.Concat(t.Links, t.Implements, t.UsesKernel)
}

func (t Target) RaceEnabled() bool        { return t.Race == nil || *t.Race }
func (t Target) QuintRequired() bool      { return t.RequireQuint == nil || *t.RequireQuint }
func (t Target) IsPlatformSpecific() bool { return t.Engine == "" || t.Engine == "lean" }

var id = regexp.MustCompile(`^[a-zA-Z0-9][a-zA-Z0-9._-]*$`)
var platform = regexp.MustCompile(`^[a-z0-9]+/[a-z0-9]+$`)
var quintID = regexp.MustCompile(`^[a-zA-Z_][a-zA-Z0-9_]*$`)

func methodSelector(s string) bool {
	// A method of a generic type is written as Set[string].Has.
	if i := strings.LastIndex(s, "]."); i >= 0 {
		_, _, ok := selector.Parse(s[:i+1])
		return ok && token.IsIdentifier(s[i+2:]) && s[i+2:] != "_"
	}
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
	if err := validatePlatforms(f.Platforms); err != nil {
		return err
	}
	targetsByName := make(map[string]Target, len(f.Targets))
	for _, t := range f.Targets {
		if !id.MatchString(t.Name) || targetsByName[t.Name].Name != "" {
			return fmt.Errorf("invalid or duplicate target name %q", t.Name)
		}
		targetsByName[t.Name] = t
		if err := t.validate(); err != nil {
			return fmt.Errorf("target %q: %w", t.Name, err)
		}
	}
	for _, t := range f.Targets {
		seen := map[string]bool{}
		for _, link := range t.LinkedTargets() {
			linked, ok := targetsByName[link]
			switch {
			case link == t.Name:
				return fmt.Errorf("target %q: cannot link to itself", t.Name)
			case !ok:
				return fmt.Errorf("target %q: linked target %q does not exist", t.Name, link)
			case slices.Contains(t.Implements, link) && linked.Engine != "quint":
				return fmt.Errorf("target %q: implements requires a Quint target, got %q", t.Name, link)
			case slices.Contains(t.UsesKernel, link) && !linked.IsPlatformSpecific():
				return fmt.Errorf("target %q: uses_kernel requires a Lean target, got %q", t.Name, link)
			case linked.Engine == "go-conformance":
				return fmt.Errorf("target %q: cannot link to go-conformance target %q; link only to lean or quint targets", t.Name, link)
			case seen[link]:
				return fmt.Errorf("target %q: duplicate link %q", t.Name, link)
			}
			seen[link] = true
		}
	}
	return nil
}

func validatePlatforms(platforms []string) error {
	if platforms != nil && len(platforms) == 0 {
		return errors.New("platforms cannot be empty")
	}
	seen := map[string]bool{}
	for _, p := range platforms {
		if !platform.MatchString(p) || seen[p] {
			return fmt.Errorf("invalid or duplicate platform %q (expected GOOS/GOARCH)", p)
		}
		seen[p] = true
	}
	return nil
}

func (t Target) validateFields(has func(string) bool) error {
	reject := func(fields ...string) error {
		for _, field := range fields {
			if has(field) {
				return fmt.Errorf("%s is not allowed for engine %q with mode %q", field, t.Engine, t.Mode)
			}
		}
		return nil
	}
	if !t.IsPlatformSpecific() {
		if err := reject("func", "machine", "profile", "contract", "proof", "helper_proofs", "platforms"); err != nil {
			return err
		}
	}
	if t.Engine != "go-conformance" {
		if err := reject("tests", "race", "require_quint", "links", "implements", "uses_kernel"); err != nil {
			return err
		}
	}
	if t.Engine != "quint" {
		if t.Engine == "go-conformance" && has("spec") {
			return reject("spec")
		}
		return reject("module", "invariant", "observations", "mode", "samples", "max_steps", "bmc_max_steps", "bmc_backend", "bmc_observations", "seed")
	}
	if err := reject("package"); err != nil {
		return err
	}
	for name, bound := range map[string]int{"samples": t.Samples, "max_steps": t.MaxSteps, "bmc_max_steps": t.BMCMaxSteps} {
		if has(name) && bound <= 0 {
			return fmt.Errorf("%s must be positive when supplied", name)
		}
	}
	if has("bmc_observations") && len(t.BMCObservations) == 0 {
		return errors.New("bmc_observations cannot be empty")
	}
	switch t.Mode {
	case "bmc":
		if has("max_steps") && has("bmc_max_steps") {
			return errors.New("choose either max_steps or bmc_max_steps for mode bmc")
		}
		return reject("observations", "samples", "seed")
	case "", "sim":
		return reject("bmc_max_steps", "bmc_backend", "bmc_observations")
	}
	return nil
}

func (t Target) validate() error {
	if !t.IsPlatformSpecific() && t.Engine != "quint" && t.Engine != "go-conformance" {
		return fmt.Errorf("unsupported engine %q", t.Engine)
	}
	fields := map[string]bool{
		"package": t.Package != "", "func": t.Func != "", "machine": t.Machine != nil,
		"profile": t.Profile != "", "spec": t.Spec != "", "contract": t.Contract != "",
		"proof": t.Proof != "", "helper_proofs": t.HelperProofs != nil, "platforms": t.Platforms != nil,
		"module": t.Module != "", "invariant": t.Invariant != "", "observations": t.Observations != nil,
		"mode": t.Mode != "", "samples": t.Samples != 0, "max_steps": t.MaxSteps != 0,
		"bmc_max_steps": t.BMCMaxSteps != 0, "bmc_backend": t.BMCBackend != "", "bmc_observations": t.BMCObservations != nil, "seed": t.Seed != "",
		"tests": t.Tests != nil, "race": t.Race != nil, "require_quint": t.RequireQuint != nil, "links": t.Links != nil, "implements": t.Implements != nil, "uses_kernel": t.UsesKernel != nil,
	}
	if err := t.validateFields(func(field string) bool { return fields[field] }); err != nil {
		return err
	}
	if t.Engine == "quint" {
		return t.validateQuint()
	}
	pkg := strings.TrimPrefix(t.Package, "./")
	if t.Package != "." && (!local(pkg) || strings.Contains(pkg, "...") || strings.HasPrefix(pkg, "-") || strings.ContainsAny(pkg, " =\t@")) {
		return fmt.Errorf("expected one package, got %q", t.Package)
	}
	if t.Engine == "go-conformance" {
		if len(t.Implements) > 0 && !t.QuintRequired() {
			return errors.New("implements requires Quint generation, remove require_quint: false")
		}
		if len(t.Tests) == 0 {
			return errors.New("tests must name at least one Go test")
		}
		return distinctIdentifiers(t.Tests, "test", goTestID)
	}
	return t.validateLean()
}

func (t Target) validateQuint() error {
	if !local(t.Spec) || !strings.HasSuffix(t.Spec, ".qnt") {
		return errors.New("spec must be a module-relative .qnt file")
	}
	if t.Module != "" && !quintIdentifier(t.Module) {
		return fmt.Errorf("invalid Quint module %q", t.Module)
	}
	if len(t.BMCObservations) > 0 && t.Module == "" {
		return errors.New("bmc_observations requires an explicit Quint module")
	}
	if !quintIdentifier(t.Invariant) {
		return fmt.Errorf("invalid Quint invariant %q", t.Invariant)
	}
	switch t.Mode {
	case "", "sim", "bmc", "both":
	default:
		return fmt.Errorf("unknown Quint mode %q", t.Mode)
	}
	switch t.BMCBackend {
	case "", "goint", "apalache":
	default:
		return fmt.Errorf("unknown bmc_backend %q (expected goint or apalache)", t.BMCBackend)
	}
	if err := distinctIdentifiers(t.Observations, "Quint observation", quintIdentifier); err != nil {
		return err
	}
	return distinctIdentifiers(t.BMCObservations, "bmc_observations entry", quintIdentifier)
}

func quintIdentifier(name string) bool {
	// Quint's identifier grammar permits some keyword tokens (such as
	// "invariant"), but not reserved words or the standalone wildcard.
	switch name {
	case "module", "const", "var", "assume", "val", "pure", "type", "def",
		"action", "run", "temporal", "nondet", "int", "str", "bool", "all", "any", "if", "else", "_",
		"and", "or", "iff", "implies", "leadsTo", "match", "import", "export", "true", "false":
		return false
	}
	return quintID.MatchString(name)
}

func distinctIdentifiers(values []string, label string, valid func(string) bool) error {
	seen := map[string]bool{}
	for _, value := range values {
		if !valid(value) || seen[value] {
			return fmt.Errorf("invalid or repeated %s %q", label, value)
		}
		seen[value] = true
	}
	return nil
}

func goTestID(name string) bool {
	suffix, ok := strings.CutPrefix(name, "Test")
	first, _ := utf8.DecodeRuneInString(suffix)
	return ok && token.IsIdentifier(name) && !unicode.IsLower(first)
}

func (t Target) validateLean() error {
	if err := validatePlatforms(t.Platforms); err != nil {
		return err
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
	// Retain explicit zero-valued keys (such as samples: 0) for engine field checks.
	var fields struct {
		Targets []map[string]yaml.Node `yaml:"targets"`
	}
	if err := doc.Decode(&fields); err != nil {
		return nil, fmt.Errorf("%s: %w", Filename, err)
	}
	for i, t := range f.Targets {
		if _, ok := fields.Targets[i]["platforms"]; ok && t.Platforms == nil {
			return nil, fmt.Errorf("target %q: platforms cannot be null", t.Name)
		}
		// YAML drops null entries when decoding a sequence into []string.
		// Never silently discard a requested witness.
		if goals, ok := fields.Targets[i]["bmc_observations"]; ok {
			if goals.Kind == yaml.AliasNode {
				goals = *goals.Alias
			}
			if len(goals.Content) != len(t.BMCObservations) {
				return nil, fmt.Errorf("target %q: bmc_observations cannot contain null", t.Name)
			}
		}
		if err := t.validateFields(func(field string) bool {
			_, present := fields.Targets[i][field]
			return present
		}); err != nil {
			return nil, fmt.Errorf("target %q: %w", t.Name, err)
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
		if t.IsPlatformSpecific() && t.Profile == "" {
			t.Profile = "auto"
		}
		if t.Engine == "quint" && t.Mode == "" {
			t.Mode = "sim"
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

// Preserve comments and omitted host defaults when add appends targets.
func appendYAML(f *File) ([]byte, error) {
	var old File
	if err := yaml.Unmarshal(f.original, &old); err != nil {
		return nil, err
	}
	n := len(old.Targets)
	if len(f.Targets) <= n || len(f.original) == 0 {
		return nil, errors.New("append requires a loaded manifest and a new target")
	}
	var doc yaml.Node
	if err := yaml.Unmarshal(f.original, &doc); err != nil {
		return nil, err
	}
	var items []*yaml.Node
	for _, t := range f.Targets[n:] {
		var item yaml.Node
		if err := item.Encode(t); err != nil {
			return nil, err
		}
		items = append(items, &item)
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
		seq.Content = append(seq.Content, items...)
		return yaml.Marshal(&doc)
	}
	if n > 0 {
		return nil, errors.New("cannot append to inherited targets")
	}
	m.Content = append(m.Content, &yaml.Node{Kind: yaml.ScalarNode, Value: "targets"}, &yaml.Node{Kind: yaml.SequenceNode, Content: items})
	return yaml.Marshal(&doc)
}

// SaveAppend atomically installs the new targets appended after Load.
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
