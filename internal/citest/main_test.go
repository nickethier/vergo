package main

import (
	"fmt"
	"math/rand/v2"
	"regexp"
	"slices"
	"strings"
	"testing"
)

func TestSplitRunsEveryUnitOnce(t *testing.T) {
	var units []unit
	for i := range 200 {
		units = append(units, unit{"example.org/p", fmt.Sprintf("Test%03d", i)})
	}
	seconds := map[string]int{"p Test000": 90, "p Test001": 60, "p Test199": 40}
	for count := 1; count <= 5; count++ {
		shards := split(units, seconds, count)
		var ran []string
		for _, shard := range shards {
			for _, u := range shard {
				ran = append(ran, u.String())
			}
		}
		if err := compare(units, ran); err != nil {
			t.Fatalf("%d shards: %v", count, err)
		}
		// Runners may list tests in any order and must still agree.
		shuffled := append([]unit(nil), units...)
		rand.Shuffle(len(shuffled), func(i, j int) { shuffled[i], shuffled[j] = shuffled[j], shuffled[i] })
		if got := split(shuffled, seconds, count); fmt.Sprint(got) != fmt.Sprint(shards) {
			t.Fatalf("%d shards depend on discovery order", count)
		}
	}
}

func TestCompareReportsGaps(t *testing.T) {
	units := []unit{{"p", "TestA"}, {"p", "TestB"}}
	for _, tc := range []struct {
		ran  []string
		want string
	}{
		{[]string{"p TestA", "p TestB"}, ""},
		{[]string{"p TestA"}, "p TestB ran 0 times"},
		{[]string{"p TestA", "p TestB", "p TestB"}, "p TestB ran 2 times"},
		{[]string{"p TestA", "p TestB", "p TestC"}, `"p TestC" ran but is not in the test suite`},
	} {
		err := compare(units, tc.ran)
		if tc.want == "" && err != nil || tc.want != "" && (err == nil || err.Error() != tc.want) {
			t.Errorf("%q: got %v, want %q", tc.ran, err, tc.want)
		}
	}
}

func TestWithout(t *testing.T) {
	a, b, c := unit{"p", "TestA"}, unit{"p", "TestB"}, unit{"q", "TestA"}
	if got := without([]unit{a, b, c}, []unit{a}); !slices.Equal(got, []unit{b, c}) {
		t.Errorf("got %v", got)
	}
}

func TestResultRequiresTheTest(t *testing.T) {
	out := "=== RUN   TestA\n    --- PASS: TestA/m12_x (0.1s)\n--- SKIP: TestB (0.00s)\n--- PASS: TestLonger (0.00s)\nPASS\n"
	for test, want := range map[string]string{
		"TestA/m12_x": "PASS", "TestB": "SKIP", "TestLong": "MISSING", "TestA": "MISSING",
	} {
		if got := result(test, out); got != want {
			t.Errorf("%s: got %s, want %s", test, got, want)
		}
	}
}

func TestPatternMatchesOneUnit(t *testing.T) {
	parts := strings.Split(unit{"p", "TestConformance/m1_a"}.pattern(), "/")
	for i, name := range []string{"TestConformance", "m1_a"} {
		re := regexp.MustCompile(parts[i])
		if !re.MatchString(name) || re.MatchString(name+"b") {
			t.Errorf("%s does not match only %s", parts[i], name)
		}
	}
}

func TestParseShard(t *testing.T) {
	if index, count, err := parseShard("2/3"); index != 2 || count != 3 || err != nil {
		t.Fatal(index, count, err)
	}
	for _, bad := range []string{"", "1", "0/3", "4/3", "a/3"} {
		if _, _, err := parseShard(bad); err == nil {
			t.Errorf("accepted %q", bad)
		}
	}
}

func TestSecondsFile(t *testing.T) {
	seconds, err := parseSeconds(secondsFile)
	if err != nil {
		t.Fatal(err)
	}
	if len(seconds) == 0 {
		t.Fatal("seconds.txt is empty")
	}
}

func TestSecondsOrder(t *testing.T) {
	for _, bad := range []string{"core TestB 5\ncore TestA 5\n", "core TestA 5\ncore TestA 6\n", "5 core TestA\n", "core TestA\n"} {
		if _, err := parseSeconds(bad); err == nil {
			t.Errorf("accepted %q", bad)
		}
	}
}

func TestLeanSummary(t *testing.T) {
	want := "Lean checked 2 modules in 2 process minutes and reused 1 results"
	if got := leanSummary("checked 90.00\nreused 0.01\nchecked 30.00\n"); got != want {
		t.Errorf("got %q, want %q", got, want)
	}
}
