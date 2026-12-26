package sorting

import (
	"cmp"
	"encoding/json"
	"fmt"
	"math/rand/v2"
	"reflect"
	"slices"
	"sort"
	"strconv"
	"testing"
)

// encode writes a list of numbers as words in two's complement, and a string
// as its bytes.
func encode(v reflect.Value) []uint64 {
	switch v.Kind() {
	case reflect.Slice:
		out := []uint64{}
		for i := range v.Len() {
			out = append(out, uint64(v.Index(i).Int()))
		}
		return out
	case reflect.String:
		out := []uint64{}
		for i := range v.Len() {
			out = append(out, uint64(v.String()[i]))
		}
		return out
	}
	panic(v.Kind())
}

// texts has lists that are short, in order, in reverse and with many ties. Go
// sorts more than twelve elements in other ways than fewer.
var texts = []string{
	"", "a", "ba", "abab", "\xff\x00z", "edcba",
	"abcdefghijklmnopqrst", "tsrqponmlkjihgfedcba", "the quick brown fox jumps over the lazy dog",
	"mississippi mississippi mississippi mississippi mississippi",
}

// TestNativeSorting prints compiled Go observations for the differential test
// in internal/core.
func TestNativeSorting(t *testing.T) {
	for _, s := range texts {
		for name, f := range map[string]any{
			"Letters": Letters, "Numbers": Numbers, "Words": Words, "Ranked": Ranked, "Lowest": Lowest, "Ties": Ties, "Board": Board, "Near": Near,
		} {
			row := struct {
				Name  string
				Arg   []uint64
				Out   [][]uint64
				Panic bool
			}{Name: name, Arg: encode(reflect.ValueOf(s))}
			for _, r := range reflect.ValueOf(f).Call([]reflect.Value{reflect.ValueOf(s)}) {
				row.Out = append(row.Out, encode(r))
			}
			data, err := json.Marshal(row)
			if err != nil {
				t.Fatal(err)
			}
			fmt.Printf("sorting/%d %s\n", strconv.IntSize, data)
		}
	}
}

// The tests below check on real Go what Vergo assumes about each sort function,
// with every list of up to six small numbers and with long ones.
func lists(yield func([]Row) bool) {
	for n := range 7 {
		for code := range 1 << (2 * n) {
			rows := make([]Row, n)
			for i := range rows {
				rows[i] = Row{code >> (2 * i) & 3, i}
			}
			if !yield(rows) {
				return
			}
		}
	}
	random := rand.New(rand.NewPCG(1, 2))
	for range 2000 {
		rows := make([]Row, random.IntN(300))
		for i := range rows {
			rows[i] = Row{random.IntN(1 + random.IntN(100)), i}
		}
		if !yield(rows) {
			return
		}
	}
}

func TestSortFunctions(t *testing.T) {
	less := func(a, b Row) int { return cmp.Compare(a.Points, b.Points) }
	for name, tc := range map[string]struct {
		sort   func([]Row)
		stable bool
	}{
		"slices.SortFunc":       {func(x []Row) { slices.SortFunc(x, less) }, false},
		"slices.SortStableFunc": {func(x []Row) { slices.SortStableFunc(x, less) }, true},
		"sort.Slice":            {func(x []Row) { sort.Slice(x, func(i, j int) bool { return x[i].Points < x[j].Points }) }, false},
		"sort.SliceStable":      {func(x []Row) { sort.SliceStable(x, func(i, j int) bool { return x[i].Points < x[j].Points }) }, true},
	} {
		for rows := range lists {
			got := slices.Clone(rows)
			tc.sort(got)
			seen := make([]bool, len(rows))
			for i, r := range got {
				if seen[r.Place] || rows[r.Place] != r {
					t.Fatalf("%s changed the elements of %v: %v", name, rows, got)
				}
				seen[r.Place] = true
				if i > 0 && (got[i-1].Points > r.Points || tc.stable && got[i-1].Points == r.Points && got[i-1].Place > r.Place) {
					t.Fatalf("%s of %v: %v", name, rows, got)
				}
			}
			again := slices.Clone(rows)
			tc.sort(again)
			if !slices.Equal(got, again) {
				t.Fatalf("%s sorts %v in two ways", name, rows)
			}
		}
	}
}

func TestSortNumbersAndTexts(t *testing.T) {
	for rows := range lists {
		var want []int // from counting, without a sort
		for p := range 101 {
			for _, r := range rows {
				if r.Points == p {
					want = append(want, p)
				}
			}
		}
		xs, ys := points(rows), points(rows)
		slices.Sort(xs)
		sort.Ints(ys)
		if !slices.Equal(xs, want) || !slices.Equal(ys, want) {
			t.Fatalf("%v: %v and %v", rows, xs, ys)
		}
		// Texts of one letter are in the order of their bytes.
		var texts, sorted []string
		for _, r := range rows {
			texts = append(texts, string([]byte{byte(100 + r.Points)}))
		}
		for _, p := range want {
			sorted = append(sorted, string([]byte{byte(100 + p)}))
		}
		again := slices.Clone(texts)
		slices.Sort(texts)
		sort.Strings(again)
		if !slices.Equal(texts, sorted) || !slices.Equal(again, sorted) {
			t.Fatalf("%q and %q", texts, again)
		}
	}
}

// A comparison that is no order can put elements anywhere, but keeps them.
func TestSortWithoutOrder(t *testing.T) {
	for rows := range lists {
		for _, by := range []func([]Row, func(a, b Row) int){slices.SortFunc[[]Row], slices.SortStableFunc[[]Row]} {
			got := slices.Clone(rows)
			by(got, func(a, b Row) int { return (a.Points*7+b.Points*5)%3 - 1 })
			slices.SortFunc(got, func(a, b Row) int { return a.Place - b.Place })
			if !slices.Equal(got, rows) {
				t.Fatalf("%v became %v", rows, got)
			}
		}
	}
}
