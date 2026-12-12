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
		{"add64", 0}, {"lower-bound", 1}, {"midpoint", 1},
	} {
		t.Run(tc.kind, func(t *testing.T) {
			src64, err := Source(tc.kind, 64)
			if err != nil {
				t.Fatal(err)
			}
			src32, err := Source(tc.kind, 32)
			if err != nil {
				t.Fatal(err)
			}
			if !strings.HasPrefix(src64, "import Model\n") || strings.Count(src64, "def Contract : Prop") != 1 {
				t.Fatal("expected one model-bound Contract")
			}
			if strings.Count(src64, "< 9223372036854775808") != tc.bounds || strings.Count(src32, "< 2147483648") != tc.bounds || strings.ReplaceAll(src32, "< 2147483648", "< 9223372036854775808") != src64 {
				t.Fatal("expected only target-specific length and index bounds to change")
			}
			if strings.Contains(src64, "theorem scan_reduction") != (tc.kind == "min" || tc.kind == "max") {
				t.Fatal("unexpected reduction lemma binding")
			}
		})
	}
}

func TestUnknownContract(t *testing.T) {
	for _, kind := range []string{"", "Reduction", "./index", "../index", "Index", "index.lean"} {
		if _, err := Source(kind, 64); err == nil {
			t.Errorf("accepted %q", kind)
		}
	}
	if _, err := Source("index", 16); err == nil {
		t.Error("accepted invalid width")
	}
}
