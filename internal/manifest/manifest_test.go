package manifest

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestStrict(t *testing.T) {
	root := t.TempDir()
	const target = "  - {name: a, package: ., func: F, contract: C.lean, proof: P.lean}\n"
	const header = "version: 1\ntargets:\n"
	for _, bad := range []string{header + target + target, header + target + "---\n", header + target + "unknown: true", header + target + "platforms: []", header + target + "version: 1", header + target + "platforms: [linux/386, linux/386]", header + target + "platforms: null"} {
		if err := os.WriteFile(filepath.Join(root, Filename), []byte(bad), 0644); err != nil {
			t.Fatal(err)
		}
		if _, err := Load(root); err == nil {
			t.Errorf("accepted %q", bad)
		}
	}
	for _, bad := range []string{"machine: [S.M]", "engine: quint", "bogus: 1", "profile: something", "helper_proofs: [P.lean]"} {
		raw := strings.Replace(header+target, "}", ", "+bad+"}", 1)
		if err := os.WriteFile(filepath.Join(root, Filename), []byte(raw), 0644); err != nil {
			t.Fatal(err)
		}
		if _, err := Load(root); err == nil {
			t.Errorf("accepted %q", raw)
		}
	}
	for _, path := range []string{"/tmp/foo", "../P", "a/../P", "\\foo", ""} {
		if local(path) {
			t.Error(path)
		}
	}
}

func TestSaveAppend(t *testing.T) {
	root := t.TempDir()
	path := filepath.Join(root, Filename)
	raw := "# intent\nversion: 1\ntargets: []\n"
	if err := os.WriteFile(path, []byte(raw), 0644); err != nil {
		t.Fatal(err)
	}
	f, err := Load(root)
	if err != nil {
		t.Fatal(err)
	}
	f.Targets = append(f.Targets, Target{Name: "take", Package: ".", Func: "Quota.Take", Contract: "C.lean", Proof: "P.lean"})
	if err := SaveAppend(root, f); err != nil {
		t.Fatal(err)
	}
	b, err := os.ReadFile(path)
	if err != nil || !strings.Contains(string(b), "# intent") || strings.Contains(string(b), "platforms:") {
		t.Fatalf("%v %s", err, b)
	}
	g, err := Load(root)
	if err != nil || len(g.Targets) != 1 || g.Targets[0].Profile != "auto" {
		t.Fatal(err, g)
	}
}
