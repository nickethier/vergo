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
	for _, bad := range []string{"machine: [S.M]", "engine: quint", "bogus: 1", "profile: something", "helper_proofs: [P.lean]", "platforms: []", "platforms: null", "platforms: [linux]", "platforms: [linux/386, linux/386]"} {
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

func TestEngineValidation(t *testing.T) {
	const lean = "name: lean-target, package: ., func: F, contract: C.lean, proof: P.lean"
	const quint = "name: quint-target, engine: quint, spec: model/Counter.qnt, invariant: safe"
	const conformance = "name: go-target, engine: go-conformance, package: ./model, tests: [TestCounter]"
	for _, tc := range []struct{ name, target string }{
		{"implicit Lean", lean},
		{"explicit Lean", lean + ", engine: lean"},
		{"Lean on other platforms", lean + ", platforms: [linux/arm]"},
		{"Quint defaults", quint},
		{"Quint sim", quint + ", mode: sim, module: Counter, observations: [size, _count], samples: 5, max_steps: 10, seed: '42'"},
		{"Quint bmc", quint + ", mode: bmc, bmc_max_steps: 20"},
		{"Quint bmc with Apalache", quint + ", mode: bmc, bmc_backend: apalache"},
		{"Quint both with goint", quint + ", mode: both, bmc_backend: goint"},
		{"Quint both", quint + ", mode: both, samples: 5, max_steps: 10, bmc_max_steps: 20, seed: '42'"},
		{"Go conformance", conformance + ", race: false, require_quint: false, links: [quint-target, lean-target]}\n  - {" + quint + "}\n  - {" + lean},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := loadTargets(t, tc.target); err != nil {
				t.Fatal(err)
			}
		})
	}
	for _, group := range []struct {
		target string
		fields []string
	}{
		{lean, []string{"engine: other", "module: Q", "invariant: safe", "observations: [size]", "mode: ''", "samples: 0", "max_steps: 1", "bmc_max_steps: 2", "bmc_backend: goint", "seed: '42'", "tests: []", "race: false", "require_quint: false", "links: [q]"}},
		{quint, []string{"package: ''", "func: F", "machine: []", "profile: auto", "contract: C.lean", "proof: P.lean", "helper_proofs: [P.lean]", "tests: [TestCounter]", "race: false", "require_quint: true", "links: [q]", "platforms: [linux/386]", "module: bad-name", "observations: ['']", "observations: [foo.bar]", "observations: [size, size]", "mode: other", "samples: -1", "max_steps: -1", "mode: both, bmc_max_steps: -1", "mode: bmc, samples: 0", "mode: bmc, seed: '42'", "bmc_max_steps: 0", "bmc_backend: goint", "mode: bmc, bmc_backend: tlc"}},
		{conformance, []string{"func: F", "machine: [S.M]", "profile: auto", "spec: M.qnt", "contract: C.lean", "proof: P.lean", "helper_proofs: [P.lean]", "platforms: [linux/386]", "module: M", "invariant: safe", "observations: [size]", "mode: bmc", "samples: 1", "max_steps: 1", "bmc_max_steps: 1", "bmc_backend: goint", "seed: '42'", "links: [missing]", "links: [go-target]", "links: [quint-target, quint-target]}\n  - {" + quint}},
	} {
		for _, field := range group.fields {
			assertInvalidTargets(t, group.target+", "+field)
		}
	}
	for _, target := range []string{
		"name: q, engine: quint, invariant: safe",
		"name: q, engine: quint, spec: Model.qnt",
		"name: g, engine: go-conformance, tests: [TestCounter]",
		"name: g, engine: go-conformance, package: .",
	} {
		assertInvalidTargets(t, target)
	}
	for _, spec := range []string{"../M.qnt", "/M.qnt", "dir/../M.qnt", "M.lean"} {
		assertInvalidTargets(t, strings.Replace(quint, "model/Counter.qnt", spec, 1))
	}
	for _, invariant := range []string{"''", "ns::safe", "4safe", "_", "module", "and"} {
		assertInvalidTargets(t, strings.Replace(quint, "invariant: safe", "invariant: "+invariant, 1))
	}
	for _, pkg := range []string{"../model", "./...", "./-model", "'./some model'"} {
		assertInvalidTargets(t, strings.Replace(conformance, "./model", pkg, 1))
	}
	for _, tests := range []string{"[]", "['']", "[Counter]", "[Testcounter]", "[Test-Case]", "[TestCounter, TestCounter]"} {
		assertInvalidTargets(t, strings.Replace(conformance, "[TestCounter]", tests, 1))
	}
	assertInvalidTargets(t, quint+", <<: {package: ''}")
}

func loadTargets(t *testing.T, targets string) (*File, error) {
	t.Helper()
	root := t.TempDir()
	raw := "version: 1\nplatforms: [linux/amd64]\ntargets:\n  - {" + targets + "}\n"
	if err := os.WriteFile(filepath.Join(root, Filename), []byte(raw), 0644); err != nil {
		t.Fatal(err)
	}
	return Load(root)
}

func assertInvalidTargets(t *testing.T, targets string) {
	t.Helper()
	if _, err := loadTargets(t, targets); err == nil {
		t.Errorf("accepted %s", targets)
	}
}

func TestEngineDefaultsAndSaveAppend(t *testing.T) {
	root := t.TempDir()
	path := filepath.Join(root, Filename)
	raw := "# intent\nversion: 1\ntargets: []\n"
	if err := os.WriteFile(path, []byte(raw), 0600); err != nil {
		t.Fatal(err)
	}
	disabled := false
	for _, target := range []Target{
		{Name: "l", Package: ".", Func: "F", Contract: "C.lean", Proof: "P.lean"},
		{Name: "q", Engine: "quint", Spec: "M.qnt", Invariant: "safe"},
		{Name: "g", Engine: "go-conformance", Package: ".", Tests: []string{"TestCounter"}, Links: []string{"q"}},
		{Name: "off", Engine: "go-conformance", Package: ".", Tests: []string{"TestCounter"}, Race: &disabled, RequireQuint: &disabled},
	} {
		f, err := Load(root)
		if err != nil {
			t.Fatal(err)
		}
		f.Targets = append(f.Targets, target)
		if err := SaveAppend(root, f); err != nil {
			t.Fatal(err)
		}
	}
	f, err := Load(root)
	if err != nil || len(f.Targets) != 4 {
		t.Fatal(err, f)
	}
	lean, quint, withDefaults, off := f.Targets[0], f.Targets[1], f.Targets[2], f.Targets[3]
	if lean.Engine != "lean" || lean.Profile != "auto" || !lean.IsPlatformSpecific() || !(Target{}).IsPlatformSpecific() {
		t.Errorf("Lean defaults: %+v", lean)
	}
	if quint.Mode != "sim" || quint.Profile != "" || quint.IsPlatformSpecific() {
		t.Errorf("Quint defaults: %+v", quint)
	}
	if !withDefaults.RaceEnabled() || !withDefaults.QuintRequired() || withDefaults.Profile != "" || withDefaults.Mode != "" || withDefaults.IsPlatformSpecific() || len(withDefaults.Links) != 1 || withDefaults.Links[0] != "q" {
		t.Errorf("Go conformance defaults: %+v", withDefaults)
	}
	if off.RaceEnabled() || off.QuintRequired() {
		t.Errorf("Go conformance explicit false did not round-trip: %+v", off)
	}
	b, err := os.ReadFile(path)
	if err != nil || !strings.Contains(string(b), "# intent") || strings.Contains(string(b), "platforms:") || strings.Contains(string(b), "profile:") || strings.Contains(string(b), "mode:") {
		t.Fatalf("unexpected saved manifest: %v\n%s", err, b)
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

func TestStrictBMCObservationsAndConformanceLinks(t *testing.T) {
	bmcWithObs := &File{
		Version: 1,
		Targets: []Target{{
			Name: "q", Engine: "quint", Spec: "m.qnt", Invariant: "safe", Mode: "bmc", Observations: []string{"o"},
		}},
	}
	if err := Validate(bmcWithObs); err == nil {
		t.Fatal("accepted observations under mode: bmc")
	}
	confToConf := &File{
		Version: 1,
		Targets: []Target{
			{Name: "c1", Engine: "go-conformance", Package: ".", Tests: []string{"TestA"}},
			{Name: "c2", Engine: "go-conformance", Package: ".", Tests: []string{"TestB"}, Links: []string{"c1"}},
		},
	}
	if err := Validate(confToConf); err == nil {
		t.Fatal("accepted go-conformance target linking to another go-conformance target")
	}
}

func TestQuintBoundsAndRelationships(t *testing.T) {
	const model = "name: m, engine: quint, spec: model.qnt, invariant: safe"
	const kernel = "name: k, package: ., func: Move, profile: move, proof: p.lean"
	const conf = "name: g, engine: go-conformance, package: ., tests: [TestG]"
	const others = "}\n  - {" + model + "}\n  - {" + kernel
	if _, err := loadTargets(t, conf+", implements: [m], uses_kernel: [k]"+others); err != nil {
		t.Fatal(err)
	}
	for _, fields := range []string{"mode: bmc, max_steps: 5, bmc_max_steps: 20", "mode: bmc, bmc_max_steps: 0", "max_steps: 0", "samples: 0", "implements: []", "uses_kernel: []"} {
		assertInvalidTargets(t, model+", "+fields)
	}
	for _, fields := range []string{"uses_kernel: [m]", "implements: [k]", "links: [m], implements: [m]", "implements: [m], require_quint: false", "implements: [none]"} {
		assertInvalidTargets(t, conf+", "+fields+others)
	}
}

func TestBMCObservations(t *testing.T) {
	const model = "name: m, engine: quint, spec: m.qnt, module: m, invariant: safe"
	assertInvalidTargets(t, "name: m, engine: quint, spec: m.qnt, invariant: safe, mode: bmc, bmc_observations: [goal]")
	for _, fields := range []string{
		"mode: bmc, bmc_observations: [twoGrants, staleRejected]",
		"mode: both, observations: [other], bmc_observations: [twoGrants, staleRejected]",
		"mode: both, observations: &goals [twoGrants, staleRejected], bmc_observations: *goals",
	} {
		f, err := loadTargets(t, model+", "+fields)
		if err != nil {
			t.Fatal(fields, err)
		}
		if got := strings.Join(f.Targets[0].BMCObservations, ","); got != "twoGrants,staleRejected" {
			t.Errorf("%s: got %q", fields, got)
		}
	}
	for _, target := range []string{
		model, model + ", mode: sim",
		"name: c, engine: go-conformance, package: ., tests: [TestG]",
		"name: k, package: ., func: Move, profile: move, proof: p.lean",
	} {
		assertInvalidTargets(t, target+", bmc_observations: [goal]")
	}
	for _, bad := range []string{
		"[]", "null", "[goal, null]", "['']", "[goal, goal]", "[ns::goal]",
		"[foo.bar]", "[not(goal)]", "['a or b']", "[true]", "[_]", "[--main=x]",
	} {
		assertInvalidTargets(t, model+", mode: bmc, bmc_observations: "+bad)
	}
}

func TestGenericMethodSelectors(t *testing.T) {
	for name, want := range map[string]bool{
		"Set.Has": true, "Set[string].Has": true, "Pair[Set[int],[]Word].Swap": true,
		"Set[].Has": false, "Set[string].": false, "Set[string]._": false, "Set[p.T].Has": false, "[string].Has": false, "Set[string].Has.Len": false,
	} {
		if got := methodSelector(name); got != want {
			t.Errorf("%s: %t", name, got)
		}
	}
}
