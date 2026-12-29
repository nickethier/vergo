package core_test

import (
	"fmt"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

// Give the model the answers that Go gets from the environment, and compare
// what the functions return.
func TestEnvironment(t *testing.T) {
	t.Setenv("GOWORK", "off")
	models := map[string]*core.Program{}
	for name, calls := range map[string]string{"Region": "os.LookupEnv", "Port": "os.Getenv", "Missing": "os.LookupEnv", "Steady": "os.Getenv"} {
		p := evalLoad(t, libraryFixture, ".", name)
		if got := p.UnknownCalls(); !slices.Equal(got, []string{calls}) {
			t.Errorf("%s: calls %v", name, got)
		}
		if text := core.ModelAssumptions([]*core.Program{p})[core.UnknownCallsKey]; !strings.Contains(text, calls) {
			t.Errorf("%s: %q", name, text)
		}
		models[name] = p
	}
	rows := 0
	for line := range strings.SplitSeq(string(runNativeFixture(t, libraryFixture, "TestNativeEnvironment")), "\n") {
		var row, port, missing int
		var set, steady bool
		var region, number, found, given string
		if n, _ := fmt.Sscanf(line, "environment %d %t %q %q %q %q %d %d %t", &row, &set, &region, &number, &found, &given, &port, &missing, &steady); n != 9 {
			continue
		}
		rows++
		// answer gives both parts of an answer. Every name but one is set.
		run := func(name string, answer func(call int) (string, bool), args ...core.Value) core.Value {
			keys := map[string]int{}
			got, err := core.EvalAnswers(models[name], args, 1<<12, func(a core.Answer) core.Value {
				key := fmt.Sprint(a.Key)
				if _, ok := keys[key]; !ok {
					keys[key] = len(keys)
				}
				v, ok := answer(keys[key])
				if a.Part == 1 {
					return core.Value{Word: bitWord(ok)}
				}
				return text(v)
			})
			if err != nil {
				t.Fatalf("%s: %v", name, err)
			}
			return got[0]
		}
		same := func(v core.Value, s string) bool { return slices.Equal(v.Slice, text(s).Slice) }
		inRegion := func(int) (string, bool) { return region, set }
		if got := run("Region", inRegion, text(""), text("none")); !same(got, found) {
			t.Errorf("%d: region %v, want %q", row, got, found)
		}
		if got := run("Region", inRegion, text("given"), text("none")); !same(got, given) {
			t.Errorf("%d: region %v, want %q", row, got, given)
		}
		if got := run("Port", func(int) (string, bool) { return number, set }); got.Word != uint64(port) {
			t.Errorf("%d: port %d, want %d", row, got.Word, port)
		}
		names := core.Value{Fields: []core.Value{text("VERGO_REGION"), text("VERGO_NOT_SET"), text("VERGO_PORT")}}
		if got := run("Missing", func(call int) (string, bool) { return "", set && call != 1 }, names); got.Word != uint64(missing) {
			t.Errorf("%d: missing %d, want %d", row, got.Word, missing)
		}
		if got := run("Steady", func(int) (string, bool) { return number, set }); got.Word != bitWord(steady) {
			t.Errorf("%d: steady %d", row, got.Word)
		}
		// Another program part can change the variable between the two reads.
		if got := run("Steady", func(call int) (string, bool) { return fmt.Sprint(call), true }); got.Word != 0 {
			t.Errorf("%d: two reads have one answer", row)
		}
	}
	if rows != 6 {
		t.Fatalf("%d rows", rows)
	}
}
