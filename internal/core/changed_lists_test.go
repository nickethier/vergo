package core_test

import (
	"reflect"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const helperFixture = "../hunt/testdata/helpers"

// The hunt compares these functions with Go for many inputs. Here one input shows
// that the callers see what a helper did to their list, on both word sizes.
func TestChangedListResults(t *testing.T) {
	list := core.Value{Slice: []uint64{5, 2, 5, 9}}
	num := func(n uint64) core.Value { return core.Value{Word: n} }
	for _, arch := range []string{"386", "amd64"} {
		t.Setenv("GOARCH", arch)
		for _, c := range []struct {
			name string
			args []core.Value
			want core.Value
		}{
			{"Join", []core.Value{list, {Slice: []uint64{7}}}, core.Value{Slice: []uint64{5, 2, 5, 9, 7}}},
			{"JoinWrongStep", []core.Value{list, {Slice: []uint64{7}}}, core.Value{Slice: []uint64{5, 7, 5, 9, 0}}},
			{"SameList", []core.Value{list}, list},
			{"JoinWrongSize", []core.Value{list, {Slice: []uint64{7}}}, core.Value{Slice: []uint64{5, 2, 5, 9, 7, 0, 0, 0}}},
			{"NamedList", []core.Value{list, num(0)}, core.Value{Slice: []uint64{6, 3, 6, 10}}},
		} {
			p := evalLoad(t, helperFixture, ".", c.name)
			q, _ := replayModel(t, p)
			for _, p := range []*core.Program{p, q} {
				got, err := core.ExecuteFuel(p, c.args, 99)
				if err != nil || got.Status != core.Returned || !reflect.DeepEqual(got.Results[0].Slice, c.want.Slice) {
					t.Errorf("%s %s: got %+v and error %v, want %v", arch, c.name, got, err, c.want.Slice)
				}
			}
		}
	}
}

// In each of these something else sees the list while a helper changes it, or
// keeps a part of it, so the copies of changed_lists.go would be wrong.
func TestChangedListAliases(t *testing.T) {
	for _, name := range []string{"BoxCopy", "CopyAfter", "CopyRead", "Leaky", "OrderSame", "PointerOf", "SetBySelf", "SortFuncSees", "SortFuncWhole"} {
		if _, err := core.Load(helperFixture, ".", name); err == nil {
			t.Errorf("Vergo accepts %s", name)
		}
	}
}

// A function that only fills a new list needs no list twice in its model.
func TestFilledListIsSmall(t *testing.T) {
	p := evalLoad(t, helperFixture, ".", "Join")
	if _, model := replayModel(t, p); len(model) > 20000 {
		t.Errorf("the model has %d bytes", len(model))
	}
}

// The method returns a slice before the next call writes through its receiver.
// Both names must still see that write after inlining and after replay.
func TestReturnedSliceSeesWrite(t *testing.T) {
	for _, arch := range []string{"386", "amd64"} {
		t.Setenv("GOARCH", arch)
		p := evalLoad(t, "../../testdata/conformance/m95_held", ".", "Returned")
		q, _ := replayModel(t, p)
		for _, model := range []*core.Program{p, q} {
			for _, v := range []uint64{0, 1, 2, 8, ^uint64(0)} {
				checkEval(t, model, []core.Value{{Word: v}}, nil, v|2)
			}
		}
	}
}

// A20 calls Add inside Arg and then reads the result with Sum. Looking up
// the receiver of Sum used to run both mutations twice in the direct model.
func TestNestedReceiverRunsOnce(t *testing.T) {
	for _, arch := range []string{"amd64", "386"} {
		t.Setenv("GOARCH", arch)
		p := evalLoad(t, "../hunt/testdata/chained", ".", "A20")
		q, _ := replayModel(t, p)
		for _, model := range []*core.Program{p, q} {
			checkEval(t, model, []core.Value{{Word: 2}, {Word: 2}}, nil, 374)
		}
	}
}
