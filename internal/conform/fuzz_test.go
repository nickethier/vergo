package conform

import (
	"math/rand/v2"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/testutil"
)

func TestFuzzMutation(t *testing.T) {
	p := Plan{Inputs: []Field{{"signed", "int8", 8, true}, {"unsigned", "uint64", 64, false}, {"flag", "bool", 1, false}}}
	a, b := rand.New(rand.NewPCG(1, 2)), rand.New(rand.NewPCG(1, 2))
	parent := Case{Inputs: []string{"-128", "18446744073709551615", "true"}}
	for i := range 256 {
		var base *Case
		if i%2 == 0 {
			base = &parent
		}
		x, y := mutate(p, nil, base, a), mutate(p, nil, base, b)
		x.ID = "x"
		if !slices.Equal(x.Inputs, y.Inputs) || p.ValidateCase(x) != nil {
			t.Fatal(x, y)
		}
	}
}

func TestFuzzCoverageMutation(t *testing.T) {
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte(testutil.GoMod("example.org/narrow")), 0600); err != nil {
		t.Fatal(err)
	}
	src := "package narrow\nfunc Score(x uint64) uint64 {if x==1{return 10};if x==2{return 20};if x==3{return 30};return 0}"
	path := filepath.Join(dir, "score.go")
	if err := os.WriteFile(path, []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	plan, p := leanFixture(t, dir, "Score")
	if err := os.WriteFile(path, []byte(strings.Replace(src, "return 30", "return 31", 1)), 0600); err != nil {
		t.Fatal(err)
	}
	opts := GenerateOptions{Samples: 128, Seed: 42}
	report := FuzzReport{Budget: time.Minute}
	b, err := Fuzz(t.Context(), dir, plan, p, opts, "", &report)
	if err != nil || report.Growth < 2 || report.SeedCorpus != 2 || report.TimedOut || b.Discarded["duplicate"] == 0 || report.PerSecond <= 0 {
		t.Fatal(err, report, b)
	}
	if err := plan.ValidateCases(b.Cases); err != nil {
		t.Fatal(err)
	}
	seen := map[string]bool{}
	for _, c := range b.Cases {
		if seen[c.Inputs[0]] {
			t.Fatal(c)
		}
		seen[c.Inputs[0]] = true
	}
	l, _, err := RunLean(t.Context(), plan, p, b.Cases, 0)
	if err != nil {
		t.Fatal(err)
	}
	g, err := RunNative(t.Context(), dir, plan, p, b.Cases)
	if err != nil {
		t.Fatal(err)
	}
	c, err := plan.Compare(b.Cases, l, g)
	if err != nil || c.Mismatched != 1 || c.First.Case.Inputs[0] != "3" || !slices.Contains(report.Corpus, c.First.Case.ID) {
		t.Fatal(c, err)
	}
	report = FuzzReport{Budget: time.Nanosecond}
	if _, err := Fuzz(t.Context(), dir, plan, p, opts, "", &report); err == nil || !report.TimedOut || report.Executions != 0 {
		t.Fatal(err, report)
	}
}
