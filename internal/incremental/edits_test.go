package incremental

import (
	"os"
	"path/filepath"
	"reflect"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/engine"
	"github.com/nickethier/vergo/internal/leanengine"
)

// Every row is a real source revision. The first rule remains valid even
// when a change in the second rule's callee invalidates its old proof.
func TestSourceEdits(t *testing.T) {
	runEdits(t, Options{Policy: engine.RequireNative, Budget: 2 * time.Minute}, 1)
}

func TestLeanEdits(t *testing.T) {
	if os.Getenv("VERGO_L7") != "1" {
		t.Skip("set VERGO_L7=1 to measure edits with Lean 4.22.0")
	}
	a, err := leanengine.New(t.Context(), leanengine.Persistent)
	if err != nil {
		t.Fatal(err)
	}
	defer a.Close()
	runEdits(t, Options{Policy: engine.RequireLean, Budget: 2 * time.Minute, Lean: a}, 3)
}

func runEdits(t *testing.T, opts Options, trials int) {
	t.Helper()
	dir := t.TempDir()
	write := func(file, text string) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(dir, file), []byte(text), 0600); err != nil {
			t.Fatal(err)
		}
	}
	write("go.mod", "module example.org/edits\n\ngo 1.26\n")
	s := Selection{Dir: dir, Patterns: []string{"."}}
	const rules = `package edits
func RuleFlip(x bool) bool { return !!x == x }
func RuleInverse(x,y uint8) bool { return Add(x,y)-y == x }
`
	renamed := strings.Replace(rules, "func RuleInverse", "\nfunc RuleUndo", 1)
	const helpers = `package edits
func Add(x,y uint8) uint8 { return x+y }
func Unused() bool { return true }
`
	unrelated := strings.Replace(helpers, "true", "false", 1)
	broken := strings.Replace(unrelated, "x+y", "x-y", 1)

	revisions := []struct {
		name, source, rules string
		hits, checks        int
		decision            Decision
	}{
		{"initial", helpers, rules, 0, 2, Checked},
		{"unrelated", unrelated, rules, 2, 2, Checked},
		{"rename", unrelated, renamed, 2, 2, Checked},
		{"callee", broken, renamed, 1, 1, Unresolved},
	}
	// A discarded pair primes the Go loader and persistent Lean process.
	// Each measured trial starts with a separate empty artifact directory.
	type pair [2]time.Duration
	elapsed := make([][]pair, len(revisions))
	start := 0
	if trials > 1 {
		start = -1
	}
	for trial := start; trial < trials; trial++ {
		cache := t.TempDir()
		for i, rev := range revisions {
			write("edits.go", rev.source)
			write("edits_test.go", rev.rules)
			var reports [2]Report
			var times pair
			for j := range 2 {
				// Alternate invocation order to reduce warm filesystem bias.
				index := (j + trial + i) & 1
				opts.CacheDir = [2]string{"", cache}[index]
				begin := time.Now()
				r, err := Verify(t.Context(), s, opts)
				times[index] = time.Since(begin)
				if err != nil || r.Decision != rev.decision || r.Policy != opts.Policy || len(r.Claims) != 2 || len(r.Roots) != 2 || len(r.Manifest) != 2 {
					t.Fatalf("%s run %d: %+v, %v", rev.name, index, r, err)
				}
				if rev.rules == renamed {
					moved := r.Manifest[1]
					if moved.Program != "example.org/edits.RuleUndo" || moved.Location.Line != 4 || r.Roots[1].Origin.Program != moved.Program {
						t.Fatalf("stale rule provenance: %+v", moved)
					}
				}
				checkEdit(t, &r, index*rev.hits, rev.checks)
				reports[index] = r
			}
			if !reflect.DeepEqual(reports[0], reports[1]) {
				t.Fatalf("%s: clean and incremental results differ: %+v / %+v", rev.name, reports[0], reports[1])
			}
			if trial < 0 {
				break
			}
			elapsed[i] = append(elapsed[i], times)
		}
	}
	for i, rev := range revisions {
		var times pair
		for j := range 2 {
			var values []time.Duration
			for _, p := range elapsed[i] {
				values = append(values, p[j])
			}
			slices.Sort(values)
			times[j] = values[len(values)/2]
		}
		t.Logf("%s %s %s reused=%d fresh_checks=%d clean=%v incremental=%v", opts.Policy, rev.name, rev.decision, rev.hits, rev.checks, times[0], times[1])
	}
}

// Normalize only per-run fields. Keep source locations, origins, canonical
// claims, checker identities, digests and audit text in the comparison.
func checkEdit(t *testing.T, r *Report, wantHits, wantChecks int) {
	t.Helper()
	hits, checks := 0, 0
	for _, c := range r.Claims {
		if len(c.Evidence) != 1 || len(c.Origins) != 1 {
			t.Fatal(c)
		}
		e := &c.Evidence[0]
		if e.Reused {
			if e.Status != engine.Candidate {
				t.Fatal("reused an unresolved result")
			}
			hits++
		}
		e.Reused = false
		e.RequestID = ""
		if e.Status != engine.Candidate {
			if r.Policy == engine.RequireNative && (e.Status != engine.Witness || e.Witness == nil) ||
				r.Policy == engine.RequireLean && e.Status != engine.Unknown {
				t.Fatalf("unexpected unresolved attempt: %+v", e)
			}
			continue
		}
		checks++
		switch r.Policy {
		case engine.RequireNative:
			if e.Native == nil || e.Native.ObligationID != c.ID {
				t.Fatal("missing native check")
			}
		case engine.RequireLean:
			if e.Lean == nil || e.Lean.ObligationID != c.ID || e.Lean.Stats.Audit == "" {
				t.Fatal("missing Lean audit")
			}
			e.Lean.RequestID = ""
			e.Lean.Stats = leanengine.Stats{Audit: e.Lean.Stats.Audit}
		}
	}
	if hits != wantHits || checks != wantChecks {
		t.Fatalf("hits/checks %d/%d, want %d/%d", hits, checks, wantHits, wantChecks)
	}
}
