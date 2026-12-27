package contracts

import (
	"strings"
	"testing"
)

func TestSpecialization(t *testing.T) {
	for _, tc := range []struct {
		kind   string
		bounds int
	}{
		{"equal", 2}, {"index", 1}, {"contains", 1}, {"min", 1}, {"max", 1},
		{"less", 0}, {"compare", 0}, {"sorted", 1}, {"lex", 2}, {"binary", 2},
		{"add64", 0}, {"lower-bound", 1}, {"midpoint", 1}, {"move", 0}, {"sequence", 0},
		{"partition", 1}, {"partial-insertion", 1}, {"sift-down", 2}, {"break-patterns", 1}, {"heap-sort", 2}, {"choose-pivot", 1}, {"pdqsort", 2}, {"sort", 2},
		{"less-by-key", 0}, {"insertion-by-key", 2}, {"partial-insertion-by-key", 1}, {"partition-equal-by-key", 1}, {"partition-by-key", 1}, {"sift-down-by-key", 2}, {"heap-sort-by-key", 2}, {"pdqsort-by-key", 2}, {"sort-by-key", 1},
		{"swap-range", 1}, {"rotate", 1}, {"insertion-stable-by-key", 2}, {"sym-merge-by-key", 1}, {"stable-by-key", 1}, {"sort-stable-by-key", 1},
	} {
		t.Run(tc.kind, func(t *testing.T) {
			src, err := Source(tc.kind)
			if err != nil {
				t.Fatal(err)
			}
			if !strings.HasPrefix(src, "import Model\n") || strings.Count(src, "def Contract : Prop") != 1 {
				t.Fatal("expected one model-bound Contract")
			}
			if strings.Count(src, "Target.intLimit") != tc.bounds || strings.Contains(src, "import Target") != (tc.bounds > 0) {
				t.Fatal("unexpected target bound usage")
			}
			if strings.Contains(src, "theorem scan_reduction") != (tc.kind == "min" || tc.kind == "max") {
				t.Fatal("unexpected reduction lemma binding")
			}
		})
	}
}

func TestUnknownContract(t *testing.T) {
	for _, kind := range []string{"", "Reduction", "./index", "../index", "Index", "index.lean"} {
		if _, err := Source(kind); err == nil {
			t.Errorf("accepted %q", kind)
		}
	}
	if _, err := Target(16); err == nil {
		t.Error("accepted invalid width")
	}
}
