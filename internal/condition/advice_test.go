package condition

import (
	"io/fs"
	"os"
	"path/filepath"
	"reflect"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/condition/testdata/views"
	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
	"github.com/nickethier/vergo/internal/testutil"
)

func checkAdvice(t *testing.T, idea Suggestion, want bool, inputs ...uint64) {
	t.Helper()
	for _, goal := range []*logic.Obligation{idea.Site.Goal, idea.Candidate} {
		got, err := goal.Eval(inputs)
		if err != nil || got != want {
			t.Fatalf("%s %v got %v,%v want %v", idea.Site.Owner.Name, inputs, got, err, want)
		}
	}
	if ok, err := idea.Sufficient.Eval(inputs); err != nil || !ok {
		t.Fatalf("insufficient candidate for %v: %v,%v", inputs, ok, err)
	}
}

func TestAdvicePaths(t *testing.T) {
	before, err := Safety(t.Context(), ".", safetySelection)
	if err != nil {
		t.Fatal(err)
	}
	ideas, err := Suggest(t.Context(), ".", safetySelection)
	if err != nil {
		t.Fatal(err)
	}
	if len(ideas) != len(before.Sites) {
		t.Fatal("missing site")
	}
	for i, idea := range ideas {
		if !reflect.DeepEqual(idea.Site, before.Sites[i]) || len(idea.Candidate.Spec().Assumptions) != 0 || idea.Domain != mc.Witnessed {
			t.Fatalf("incorrect provenance or viability: %+v", idea)
		}
		switch idea.Site.Owner.Name {
		case "Guarded", "Reviewed":
			checkAdvice(t, idea, true, 1, 0)
		case "Reversed", "Remainder", "Argument":
			checkAdvice(t, idea, false, 1, 0)
		case "Wrapped":
			checkAdvice(t, idea, false, 255)
		case "Ordered":
			if idea.Site.Operation == "%" {
				checkAdvice(t, idea, true, 0, 0)
				checkAdvice(t, idea, false, 1, 0)
			}
		}
	}
	after, err := Safety(t.Context(), ".", safetySelection)
	if err != nil || !reflect.DeepEqual(before, after) {
		t.Fatalf("inference changed verification plan: %v", err)
	}
	if _, err := Suggest(t.Context(), ".", mc.Selection{Patterns: []string{"./testdata/safety/blocked"}}); err == nil {
		t.Fatal("suggested from incomplete safety plan")
	}
}

func TestAdviceNoWrites(t *testing.T) {
	t.Setenv("GOWORK", "off")
	dir := t.TempDir()
	want := map[string]string{"go.mod": testutil.GoMod("example.org/app"), "app.go": "package app\nfunc Divide(x,y uint8)uint8{return x/y}\n", ".vergo/receipt": "no evidence"}
	if err := os.Mkdir(filepath.Join(dir, ".vergo"), 0700); err != nil {
		t.Fatal(err)
	}
	for file, content := range want {
		if err := os.WriteFile(filepath.Join(dir, file), []byte(content), 0600); err != nil {
			t.Fatal(err)
		}
	}
	ideas, err := Suggest(t.Context(), dir, mc.Selection{Patterns: []string{"."}})
	if err != nil || len(ideas) != 1 {
		t.Fatalf("unannotated function: %v, %v", ideas, err)
	}
	checkAdvice(t, ideas[0], false, 1, 0)
	got := map[string]string{}
	if err := fs.WalkDir(os.DirFS(dir), ".", func(path string, d fs.DirEntry, err error) error {
		if err != nil || d.IsDir() {
			return err
		}
		b, err := os.ReadFile(filepath.Join(dir, path))
		got[path] = string(b)
		return err
	}); err != nil || !reflect.DeepEqual(got, want) {
		t.Fatalf("source or receipt changed: %v, %v", got, err)
	}
}

func TestAdviceViability(t *testing.T) {
	// Under the authored x==0, a candidate requiring nonzero x is
	// vacuous, even though it admits values outside the declared domain.
	for _, tc := range []struct {
		sort   logic.Sort
		want   mc.Domain
		detail string
	}{
		{logic.BV8, mc.Empty, "Vacuous"}, {logic.BV64, mc.Unknown, "Unknown"},
	} {
		spec := logic.Spec{Width: 64, Inputs: []logic.Sort{tc.sort}, Nodes: []logic.Node{
			{Op: logic.Arg, Sort: tc.sort}, {Op: logic.Const, Sort: tc.sort}, {Op: logic.Eq, Sort: logic.Bool, Args: []uint32{0, 1}},
		}, Conclusion: 2}
		d := mc.Declaration{Clauses: []mc.Clause{{Kind: mc.Requires, Predicate: mustNew(t, spec)}}}
		spec.Assumptions = []uint32{2}
		spec.Nodes = append(spec.Nodes, logic.Node{Op: logic.Not, Sort: logic.Bool, Args: []uint32{2}})
		spec.Conclusion = 3
		idea, err := suggestAt(SafetySite{Goal: mustNew(t, spec)}, d)
		if err != nil || idea.Domain != tc.want || !strings.Contains(idea.Detail, tc.detail) {
			t.Fatalf("%+v, %v", idea, err)
		}
		checkAdvice(t, idea, false, 0)
		checkAdvice(t, idea, true, 1)
	}
}

func TestAdviceWrapping(t *testing.T) {
	// Preserve used+fee <= limit with Go byte addition. No extra
	// no-overflow premise is justified by this comparison.
	goal := mustNew(t, logic.Spec{Width: 64, Inputs: []logic.Sort{logic.BV8, logic.BV8, logic.BV8}, Nodes: []logic.Node{
		{Op: logic.Arg, Sort: logic.BV8}, {Op: logic.Arg, Sort: logic.BV8, Value: 1}, {Op: logic.Arg, Sort: logic.BV8, Value: 2},
		{Op: logic.Add, Sort: logic.BV8, Args: []uint32{0, 1}}, {Op: logic.Le, Sort: logic.Bool, Args: []uint32{3, 2}},
	}, Conclusion: 4})
	idea, err := suggestAt(SafetySite{Goal: goal}, mc.Declaration{})
	if err != nil {
		t.Fatal(err)
	}
	checkAdvice(t, idea, true, 255, 1, 0)
	checkAdvice(t, idea, false, 254, 1, 0)
}

func TestAdviceViews(t *testing.T) {
	ideas, err := Suggest(t.Context(), ".", mc.Selection{Patterns: []string{"./testdata/views"}})
	if err != nil {
		t.Fatal(err)
	}
	find := func(name string) Suggestion {
		t.Helper()
		i := slices.IndexFunc(ideas, func(s Suggestion) bool { return s.Site.Owner.Name == name })
		if i < 0 {
			t.Fatalf("missing %s", name)
		}
		return ideas[i]
	}
	first := find("First")
	if len(first.Affected) != 1 || first.Affected[0].Caller.Name != "Process" || first.Affected[0].Callee != first.Site.Owner {
		t.Fatalf("lost caller: %+v", first)
	}
	if nativeSafe(func() { views.First(nil) }) || !nativeSafe(func() { views.Process(nil) }) {
		t.Fatal("expected only First(nil) to panic")
	}
	checkAdvice(t, first, false, 0, 0)
	checkAdvice(t, first, false, 0, 3)
	checkAdvice(t, first, true, 1, 1)
	checkAdvice(t, find("Process"), true, 0, 0)
	lookup := find("Lookup")
	checkAdvice(t, lookup, false, 1, 3, 1)
	checkAdvice(t, lookup, true, 1, 3, 0)
	window := find("Window")
	checkAdvice(t, window, true, 1, 3, 0, 3)
	checkAdvice(t, window, false, 1, 3, 0, 4)
	ptr := find("Deref")
	checkAdvice(t, ptr, false, 1)
	checkAdvice(t, ptr, true, 0)
}
