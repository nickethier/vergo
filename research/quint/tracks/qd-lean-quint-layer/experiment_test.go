package qd

import (
	"encoding/json"
	"math"
	"path/filepath"
	"testing"

	"github.com/nickethier/vergo/research/quint/fixtures/transfer"
)

func TestEvidencePacket(t *testing.T) {
	t.Setenv("GOWORK", "off")
	dir, err := filepath.Abs(".")
	if err != nil {
		t.Fatal(err)
	}
	p, err := Run(t.Context(), dir, t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	want := map[string]string{
		"lean_move": "proved_unbounded", "lean_wrap": "refuted",
		"clean_sim": "simulated", "clean_bmc": "checked_bounded",
		"lock_gap": "refuted", "double_commit": "refuted",
		"deadlock": "vacuous_spec", "bounded_wrap": "checked_bounded",
	}
	for _, r := range p.Results {
		if r.Tier != want[r.ID] {
			t.Errorf("%s: got %s, want %s", r.ID, r.Tier, want[r.ID])
		}
		delete(want, r.ID)
		if r.ID == "clean_sim" || r.ID == "deadlock" {
			if len(r.Witnesses) != 6 {
				t.Errorf("%s: incomplete witness set: %v", r.ID, r.Witnesses)
			}
			for name, count := range r.Witnesses {
				if (count > 0) != (r.ID == "clean_sim") {
					t.Errorf("%s: %s count %d", r.ID, name, count)
				}
			}
		}
	}
	if len(want) != 0 {
		t.Errorf("missing results: %v", want)
	}
	if len(p.Inputs) == 0 || len(p.Specs) == 0 || len(p.Tools) == 0 || len(p.TrustBoundary) == 0 {
		t.Error("incomplete provenance")
	}
	raw, err := json.Marshal(p)
	if err != nil {
		t.Fatal(err)
	}
	t.Logf("EVIDENCE %s", raw)
}

func TestNativeCounterexamples(t *testing.T) {
	l := transfer.NewVariant(2, 0, transfer.MutantDoubleCommit)
	if !l.Reserve("0", 1) || !l.Commit("0") || !l.Commit("0") || l.Snapshot().Pool != (transfer.Pool{A: 0, B: 2}) {
		t.Fatal("C1-M2 witness did not debit twice")
	}
	l = transfer.NewVariant(1, math.MaxUint64, transfer.MutantOverflowKernel)
	if !l.Reserve("0", 1) || !l.Commit("0") || l.Snapshot().Pool != (transfer.Pool{}) {
		t.Fatal("C1-M3 witness did not wrap")
	}
}
