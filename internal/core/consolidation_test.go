package core_test

import (
	"crypto/sha256"
	"encoding/json"
	"os/exec"
	"path/filepath"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/manifest"
)

// BenchmarkConsolidation records the whole declared conformance surface and
// isolates a few Lean replays. Extraction is outside both timed regions.
func BenchmarkConsolidation(b *testing.B) {
	b.Setenv("GOOS", "linux")
	b.Setenv("GOWORK", "off")
	for _, arch := range []string{"386", "amd64"} {
		b.Run(arch, func(b *testing.B) {
			b.Setenv("GOARCH", arch)
			b.Run("Inventory", benchmarkInventory)
			if _, err := exec.LookPath("lean"); err != nil {
				return
			}
			for _, tc := range []struct{ dir, fn string }{
				{frameFixture, "Inline"}, {frameFixture, "Direct"}, {frameFixture, "Callback"}, {frameFixture, "Mixed"},
				{"../../testdata/conformance/m27_readers", "Inspect"},
				{"../../testdata/conformance/m36_pointers", "Select"},
			} {
				b.Run(tc.fn, func(b *testing.B) {
					p, err := core.Load(tc.dir, ".", tc.fn)
					if err != nil {
						b.Fatal(err)
					}
					model, err := core.Render(p, "auto")
					if err != nil {
						b.Fatal(err)
					}
					for b.Loop() {
						if _, out, err := check.Run(model + pageOracleAudit); err != nil {
							b.Fatalf("%v: %.1000s", err, out)
						}
					}
					b.ReportMetric(float64(len(model)), "Lean-B/op")
				})
			}
		})
	}
}

func benchmarkInventory(b *testing.B) {
	files, err := filepath.Glob("../../testdata/conformance/*/vergo.yaml")
	if err != nil || len(files) == 0 {
		b.Fatalf("conformance manifests: %v", err)
	}
	type input struct {
		name, profile, model string
		wire                 []byte
	}
	var cases []input
	evidence := sha256.New()
	enc := json.NewEncoder(evidence)
	var size int
	for _, file := range files {
		dir := filepath.Dir(file)
		m, err := manifest.Load(dir)
		if err != nil {
			b.Fatal(err)
		}
		for _, t := range m.Targets {
			p, err := core.Load(dir, t.Package, t.Func)
			if err != nil {
				b.Fatalf("%s %s: %v", dir, t.Func, err)
			}
			wire, err := json.Marshal(p)
			if err != nil {
				b.Fatal(err)
			}
			model, abi, err := core.RenderWithInterface(p, t.Profile)
			if err != nil {
				b.Fatalf("%s %s: %v", dir, t.Func, err)
			}
			name := filepath.Base(dir) + "/" + t.Name
			if err := enc.Encode([]any{name, json.RawMessage(wire), abi, core.ModelAssumptions([]*core.Program{p})}); err != nil {
				b.Fatal(err)
			}
			cases = append(cases, input{name, t.Profile, model, wire})
			size += len(model)
		}
	}
	b.Logf("IR, interface and assumptions SHA-256 %x", evidence.Sum(nil))
	for b.Loop() {
		for _, tc := range cases {
			var restored core.Program
			if err := json.Unmarshal(tc.wire, &restored); err != nil {
				b.Fatal(err)
			}
			model, err := core.Render(&restored, tc.profile)
			if err != nil {
				b.Fatalf("%s: %v", tc.name, err)
			}
			if model != tc.model {
				b.Fatalf("%s: restored model differs", tc.name)
			}
		}
	}
	b.ReportMetric(float64(len(cases)), "targets/op")
	b.ReportMetric(float64(size), "Lean-B/op")
}
