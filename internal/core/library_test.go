package core_test

import (
	"fmt"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const libraryFixture = "../../testdata/conformance/m127_library"

// Compare compiled functions that use small parts of Go's library with fresh and
// restored IR and with Lean.
func TestLibrary(t *testing.T) {
	const inputs = 8
	list := observed{"text", []string{"list"}, inputs}
	checkObservations(t, libraryFixture, "TestNativeLibrary", "library", map[string]observed{
		"Sorted": list, "Copied": list, "Narrow": list, "Compared": list,
		"Middle":   {"text", []string{"int"}, inputs},
		"Ends":     {"text", []string{"int", "int"}, inputs},
		"Reversed": {"text", []string{"text"}, inputs}, "Unique": {"text", []string{"text"}, inputs},
		"Turned": list, "Runs": list,
		"SearchInt":    {"text", []string{"int", "int"}, inputs},
		"SearchString": {"text", []string{"int"}, inputs}, "SearchFloat": {"text", []string{"int"}, inputs},
	}, nil)
}

// Compare min and max on pairs of special values with IR and Lean, also the
// sign of 0. When Go returns a NaN, the model returns a fixed one.
func TestFloatOrder(t *testing.T) {
	t.Setenv("GOWORK", "off")
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")
	pairs := map[string][][3]uint64{}
	for line := range strings.SplitSeq(string(runNativeFixture(t, libraryFixture, "TestNativeOrder")), "\n") {
		var name string
		var r [3]uint64
		if n, _ := fmt.Sscanf(line, "order/64 %s %d %d %d", &name, &r[0], &r[1], &r[2]); n == 4 {
			pairs[name] = append(pairs[name], r)
		}
	}
	for name, width := range map[string]int{"Least": 64, "Most": 64, "Least32": 32, "Most32": 32} {
		t.Run(name, func(t *testing.T) {
			p := evalLoad(t, libraryFixture, ".", name)
			q, model := replayModel(t, p)
			if len(pairs[name]) != 256 {
				t.Fatalf("%d pairs", len(pairs[name]))
			}
			var probes strings.Builder
			var table []string
			for _, r := range pairs[name] {
				want := oneNaN(r[2], width)
				for _, p := range []*core.Program{p, q} {
					got, err := core.Execute(p, []core.Value{{Word: r[0]}, {Word: r[1]}})
					if err != nil || got.Status != core.Returned || got.Results[0].Word != want {
						t.Fatalf("%d %d: got %+v %v, want %d", r[0], r[1], got, err, want)
					}
				}
				table = append(table, fmt.Sprintf("(%d, %d, %d)", r[0], r[1], want))
			}
			for _, fn := range []string{"implementation", "interpreted"} {
				for part := range slices.Chunk(table, 64) {
					fmt.Fprintf(&probes, "\nexample : ([%s] : List (BitVec %d × BitVec %[2]d × BitVec %[2]d)).all (fun (x, y, r) => %s x y == r) = true := by decide +kernel\n",
						strings.Join(part, ", "), width, fn)
				}
			}
			checkOracleLean(t, model, probes.String())
		})
	}
}

// Compare the character classes with Go around some of the characters where Go
// changes its answer.
func TestCharacterClasses(t *testing.T) {
	t.Setenv("GOWORK", "off")
	turns := map[string][]int{}
	for line := range strings.SplitSeq(string(runNativeFixture(t, libraryFixture, "TestNativeCharacters")), "\n") {
		var name string
		var r int
		if n, _ := fmt.Sscanf(line, "characters %s %d", &name, &r); n == 2 {
			turns[name] = append(turns[name], r)
		}
	}
	if len(turns["print"]) < 1000 || len(turns["graphic"]) < 1000 || len(turns["kana"]) < 10 {
		t.Fatalf("characters: %d %d %d", len(turns["print"]), len(turns["graphic"]), len(turns["kana"]))
	}
	for _, c := range []struct {
		function string
		names    []string
	}{{"Shown", []string{"print", "graphic"}}, {"Kana", []string{"kana"}}} {
		p := evalLoad(t, libraryFixture, ".", c.function)
		for i, name := range c.names {
			// Checking the program with its tables takes most of the time, once per call.
			for at := 0; at < len(turns[name]); at += max(1, len(turns[name])/12) {
				turn := turns[name][at]
				for r, want := range map[int]bool{turn - 1: at%2 == 1, turn: at%2 == 0} {
					got, err := core.Execute(p, []core.Value{{Word: uint64(int64(r))}})
					if err != nil || got.Status != core.Returned || (got.Results[i].Word == 1) != want {
						t.Fatalf("%s %d: got %+v %v, want %v", name, r, got, err, want)
					}
				}
			}
		}
	}
}

// Compare functions that only ask for the keys of a map with Go. The elements
// are pointers, functions, channels and interfaces.
func TestOpaqueMaps(t *testing.T) {
	t.Setenv("GOWORK", "off")
	rows := map[string][4][]uint64{}
	for line := range strings.SplitSeq(string(runNativeFixture(t, libraryFixture, "TestNativeMaps")), "\n") {
		var row int
		var name string
		out := make([]uint64, 2)
		if n, _ := fmt.Sscanf(line, "maps %d %s %d %d", &row, &name, &out[0], &out[1]); n >= 3 {
			r := rows[name]
			r[row] = out[:n-2]
			rows[name] = r
		}
	}
	element := core.Value{Fields: []core.Value{}}
	b := text("b")
	for name, input := range map[string]func(names, numbers core.Value) []core.Value{
		"Fees.Count": func(names, _ core.Value) []core.Value { return []core.Value{{Fields: []core.Value{names, {Word: 5}}}} },
		"Pays": func(names, _ core.Value) []core.Value {
			return []core.Value{{Fields: []core.Value{{Word: 1}, {Fields: []core.Value{names, {}}}}}, b}
		},
		"Bus.Handles": func(names, _ core.Value) []core.Value {
			return []core.Value{{Fields: []core.Value{names, {Word: 1}}}, b}
		},
		"Waiting": func(_, numbers core.Value) []core.Value { return []core.Value{numbers} },
		"Extras":  func(names, _ core.Value) []core.Value { return []core.Value{names, b} },
	} {
		p := evalLoad(t, libraryFixture, ".", name)
		q, _ := replayModel(t, p)
		if text := fmt.Sprint(core.ModelAssumptions([]*core.Program{p})); !strings.Contains(text, "The proof says nothing about the elements.") {
			t.Errorf("%s: assumptions %s", name, text)
		}
		for n, want := range rows[name] {
			var names, numbers core.Value
			for i := range n {
				names.Fields = append(names.Fields, core.Value{Fields: []core.Value{text(string(rune('a' + i))), element}})
				numbers.Fields = append(numbers.Fields, core.Value{Fields: []core.Value{{Word: uint64(i)}, element}})
			}
			for _, p := range []*core.Program{p, q} {
				got, err := core.Execute(p, input(names, numbers))
				if err != nil || got.Status != core.Returned || len(want) == 0 {
					t.Fatalf("%s %d: %+v %v", name, n, got, err)
				}
				for i, w := range want {
					if got.Results[i].Word != w {
						t.Errorf("%s %d: got %+v, want %v", name, n, got, want)
					}
				}
			}
		}
	}
}

func TestLibraryRejections(t *testing.T) {
	const field, moved = "is not modeled", "earlier append or store may have overwritten"
	for name, want := range map[string]string{
		"Alias": moved, "Cleared": moved, "Turn": "something else may reach", "Closest": "elements of type float64 that the model cannot compare",
		"Pay": field, "Bus.Publish": field, "Shared": "unsupported argument", "Drop": "unsupported argument",
		"Text": field, "Label": "StringData",
	} {
		if _, err := core.Load(libraryFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: got %v", name, err)
		}
	}
}
