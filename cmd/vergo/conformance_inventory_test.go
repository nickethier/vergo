package main

import (
	"bytes"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/manifest"
	"go.yaml.in/yaml/v3"
)

// Independent of discovery. Dropping a whole suite, target or challenge
// must require a visible change to the reviewed inventory as well.
type targetCoverage struct {
	Challenges []string `yaml:"challenges"`
	Gap        string   `yaml:"gap"`
}

func decodeConformance(data []byte, dst any) error {
	d := yaml.NewDecoder(bytes.NewReader(data))
	d.KnownFields(true)
	if err := d.Decode(dst); err != nil {
		return err
	}
	if err := d.Decode(new(any)); err != io.EOF {
		return fmt.Errorf("unexpected trailing YAML")
	}
	return nil
}

func readConformance(t *testing.T, path string, dst any) {
	t.Helper()
	data, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	if err := decodeConformance(data, dst); err != nil {
		t.Fatalf("%s: %v", path, err)
	}
}

func reconcileSuite(s conformanceSuite, file *manifest.File, coverage map[string]targetCoverage) error {
	if len(s.Packages) == 0 || len(file.Targets) == 0 || len(file.Targets) != len(coverage) {
		return fmt.Errorf("expected packages and %d inventoried targets, got %d targets", len(coverage), len(file.Targets))
	}
	targets := map[string]manifest.Target{}
	for _, target := range file.Targets {
		targets[target.Name] = target
	}
	seen := map[string]bool{}
	byTarget := map[string][]string{}
	for _, ch := range s.Challenges {
		if ch.Name == "" || seen[ch.Name] || filepath.Base(ch.Name) != ch.Name || !filepath.IsLocal(ch.Name) {
			return fmt.Errorf("duplicate or invalid challenge ID %q", ch.Name)
		}
		seen[ch.Name] = true
		if !filepath.IsLocal(ch.File) || ch.Old == "" || ch.New == nil || ch.Old == *ch.New || strings.TrimSpace(ch.Witness) == "" {
			return fmt.Errorf("%s: missing source mutation or witness", ch.Name)
		}
		target, ok := targets[ch.Target]
		if !ok || ch.Package != target.Package || ch.Func != target.Func {
			return fmt.Errorf("%s: challenge does not match manifest target %q", ch.Name, ch.Target)
		}
		byTarget[ch.Target] = append(byTarget[ch.Target], ch.Name)
	}
	for _, target := range file.Targets {
		want := coverage[target.Name]
		got := byTarget[target.Name]
		hasGap := strings.TrimSpace(want.Gap) != ""
		hasChallenges := len(want.Challenges) > 0
		if hasChallenges == hasGap {
			return fmt.Errorf("%s: inventory must specify challenge IDs or an explained gap", target.Name)
		}
		slices.Sort(got)
		if !slices.Equal(got, want.Challenges) {
			return fmt.Errorf("%s: got challenge IDs %v, want %v in sorted order", target.Name, got, want.Challenges)
		}
	}
	return nil
}

func TestConformanceInventory(t *testing.T) {
	for _, bad := range []string{"chalenges: []", "challenges: [{witnes: abc}]", "name: x\n---\nname: y", "name: x\nname: y"} {
		if decodeConformance([]byte(bad), new(conformanceSuite)) == nil {
			t.Errorf("accepted %q", bad)
		}
	}
	ch := conformanceChallenge{Name: "change", Target: "f", Package: ".", Func: "F", File: "f.go", Old: "1", New: new("2"), Witness: "return F()==1"}
	file := &manifest.File{Targets: []manifest.Target{{Name: "f", Package: ".", Func: "F"}}}
	suite := conformanceSuite{Packages: []conformancePackage{{Path: "p"}}, Challenges: []conformanceChallenge{ch}}
	inv := map[string]targetCoverage{"f": {Challenges: []string{"change"}}}
	if err := reconcileSuite(suite, file, inv); err != nil {
		t.Fatal(err)
	}
	for _, bad := range []targetCoverage{{}, {Gap: "undocumented change", Challenges: []string{"change"}}, {Gap: "stale gap"}} {
		if reconcileSuite(suite, file, map[string]targetCoverage{"f": bad}) == nil {
			t.Errorf("accepted inconsistent inventory %+v", bad)
		}
	}
	for _, change := range []func(*conformanceChallenge){
		func(c *conformanceChallenge) { c.Name = "other" },
		func(c *conformanceChallenge) { c.New = &c.Old },
		func(c *conformanceChallenge) { c.New = nil },
		func(c *conformanceChallenge) { c.Func = "G" },
		func(c *conformanceChallenge) { c.Witness = "" },
	} {
		bad := ch
		change(&bad)
		suite.Challenges = []conformanceChallenge{bad}
		if reconcileSuite(suite, file, inv) == nil {
			t.Errorf("accepted %+v", bad)
		}
	}
	for _, bad := range [][]conformanceChallenge{nil, {ch, ch}} {
		suite.Challenges = bad
		if reconcileSuite(suite, file, inv) == nil {
			t.Errorf("accepted %+v", bad)
		}
	}
}
