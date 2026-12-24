package core_test

import (
	"encoding/json"
	"fmt"
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const cacheFixture = "../../testdata/conformance/m61_cache"

// Compare compiled constructors that set fields without a model with fresh and
// restored IR and both Lean definitions.
func TestSkippedStores(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	type row struct {
		Name string
		Args []int64
		Out  [][]uint64
	}
	shapes := map[string]struct {
		results []string
		count   int
	}{
		"Apart": {[]string{"int", "int"}, 7},
		"Fits":  {[]string{"bool"}, 196},
		"Local": {[]string{"bool"}, 49},
		"New":   {[]string{"cache"}, 7},
		"Open":  {[]string{"cache", "bool"}, 7},
		"Reset": {[]string{"int", "bool"}, 49},
	}
	fields := func(v ...core.Value) core.Value { return core.Value{Fields: v} }
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			rows := map[string][]row{}
			for line := range strings.SplitSeq(string(runNativeFixture(t, cacheFixture, "TestNativeCache")), "\n") {
				if data, ok := strings.CutPrefix(line, fmt.Sprintf("cache/%d ", bits)); ok {
					var r row
					if err := json.Unmarshal([]byte(data), &r); err != nil {
						t.Fatal(err)
					}
					rows[r.Name] = append(rows[r.Name], r)
				}
			}
			for name, shape := range shapes {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, cacheFixture, ".", name)
					q, model := replayModel(t, p)
					if len(rows[name]) != shape.count {
						t.Fatalf("%d observations", len(rows[name]))
					}
					var probes strings.Builder
					for _, r := range rows[name] {
						var args, want []core.Value
						var results []string
						input := ""
						for _, a := range r.Args {
							args = append(args, coreWord("int", []uint64{uint64(a)}))
							input += " " + leanWord("int", []uint64{uint64(a)})
						}
						for i, out := range r.Out {
							if shape.results[i] != "cache" {
								want = append(want, coreWord(shape.results[i], out))
								results = append(results, leanWord(shape.results[i], out))
								continue
							}
							var words []core.Value
							var lean []any
							for _, n := range out {
								words = append(words, coreWord("int", []uint64{n}))
								lean = append(lean, leanWord("int", []uint64{n}))
							}
							mutex := fields(fields([]core.Value{}...), fields(core.Value{}, core.Value{}))
							want = append(want, fields(mutex, words[0], words[1], fields(words[2])))
							results = append(results, fmt.Sprintf("⟨⟨⟨⟩,⟨0,0⟩⟩,%s,%s,⟨%s⟩⟩", lean...))
						}
						for _, p := range []*core.Program{p, q} {
							got, err := core.Execute(p, args)
							if err != nil || got.Status != core.Returned || !reflect.DeepEqual(got.Results, want) {
								t.Fatalf("%s%s: got %+v %v, want %+v", name, input, got, err, want)
							}
						}
						output := strings.Join(results, ",")
						if len(results) > 1 {
							output = "(" + output + ")"
						}
						oracleExample(&probes, input, output)
					}
					checkOracleLean(t, model, probes.String())
				})
			}
		})
	}
}

// A field without a model can be set only in a struct that the function made,
// and only to a value that nothing else holds.
func TestSkippedStoreUses(t *testing.T) {
	const items, wake = "field items of type map[string]int64 is not modeled", "field wake of type chan struct{} is not modeled"
	for name, want := range map[string]string{
		"Address":     items,
		"Cache.Clear": items,
		"Captured":    "field onEvict of type func(int64) is not modeled",
		"Cleared":     items,
		"Compared":    items,
		"Copy":        "result of type",
		"Early":       "used where its error may be non-nil",
		"Emptied":     "unsupported argument",
		"Filled":      items,
		"Given":       items,
		"Huge":        wake,
		"Kept":        items,
		"Made":        items,
		"Moved":       items,
		"Read":        items,
		"Reserved":    items,
		"Shared":      items,
		"Sized":       wake,
		"Value":       "result of type",
	} {
		if _, err := core.LoadMemory(cacheFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
}

// Only a pointer to a new struct can leave the function with skipped fields.
func TestSkippedStoreBoundary(t *testing.T) {
	p, _ := replayModel(t, evalLoad(t, cacheFixture, ".", "New"))
	p.NewResults = nil
	if err := core.Validate(p); err == nil || !strings.Contains(err.Error(), "result has fields") {
		t.Fatalf("got %v", err)
	}
	p = evalLoad(t, cacheFixture, ".", "New")
	if text := fmt.Sprint(core.ModelAssumptions([]*core.Program{p})); !strings.Contains(text, "items (map[string]int64)") || !strings.Contains(text, "never reads them") {
		t.Fatalf("the report does not list the skipped fields: %s", text)
	}
}
