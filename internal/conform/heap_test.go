package conform

import (
	"errors"
	"runtime"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/manifest"
)

func TestHeapRejectBeforeExecution(t *testing.T) {
	for _, tc := range []struct {
		dir, fn string
		good    HeapCase
		bad     []HeapCase
	}{
		{"m16_memory", "Update", HeapCase{Objects: [][]string{{"9", "2"}}, Roots: []int{1, 1}, Args: []string{"0"}}, []HeapCase{
			{Roots: []int{0}, Args: []string{"0"}},
			{Roots: []int{0, 1}, Args: []string{"0"}},
			{Roots: []int{-1, 0}, Args: []string{"0"}},
			{Roots: []int{0, 0}, Objects: [][]string{{"9", "2"}}, Args: []string{"0"}},
			{Roots: []int{1, 1}, Objects: [][]string{{"9", "65536"}}, Args: []string{"0"}},
			{Roots: []int{0, 0}, Args: []string{"01"}},
			{Roots: []int{0, 0}, Args: []string{"0"}, Windows: []WindowRef{{}}},
		}},
		{"m17_storage", "Spare", HeapCase{Objects: [][]string{{"18446744073709551615"}}, Windows: []WindowRef{{1, 0, 0, 1}}}, []HeapCase{
			{Windows: []WindowRef{{0, 0, 0, 1}}},
			{Windows: []WindowRef{{1, 0, 1, 0}}, Objects: [][]string{{"1"}}},
			{Windows: []WindowRef{{1, 1, 1, 1}}, Objects: [][]string{{"1"}}},
			{Windows: []WindowRef{{1, int(^uint(0) >> 1), 1, 1}}, Objects: [][]string{{"1"}}},
			{Windows: []WindowRef{{1, 0, 0, 0}}, Objects: [][]string{nil}},
			{Windows: []WindowRef{{1, 0, 0, 0}}, Objects: [][]string{make([]string, 65)}},
			{Windows: []WindowRef{{1, 0, 0, 1}}, Objects: [][]string{{"18446744073709551616"}}},
			{Windows: []WindowRef{{}}, Surplus: 65},
		}},
	} {
		t.Run(tc.fn, func(t *testing.T) {
			dir := "../../testdata/conformance/" + tc.dir
			p, err := core.Load(dir, ".", tc.fn)
			if err != nil {
				t.Fatal(err)
			}
			target := manifest.Target{Name: "test", Package: ".", Func: tc.fn}
			platform := runtime.GOOS + "/" + runtime.GOARCH
			plan, err := NewHeapPlan(target, platform, p)
			if err != nil {
				t.Fatal(err)
			}
			if _, err := NewPlan(target, platform, p); err == nil {
				t.Fatal("scalar runner accepted heap")
			}
			tc.good.ID = "first"
			stop := errors.New("stop before execution")
			check := func(string) error { return stop }
			if _, _, err := RunHeap(t.Context(), dir, plan, p, []HeapCase{tc.good}, check); !errors.Is(err, stop) {
				t.Fatal(err)
			}
			for i, c := range tc.bad {
				c.ID = "bad"
				if _, digest, err := RunHeap(t.Context(), dir, plan, p, []HeapCase{tc.good, c}, check); err == nil || digest != "" || !strings.Contains(err.Error(), "bad") {
					t.Errorf("case %d reached rendering or failed for wrong reason: %v", i, err)
				}
			}
			if err := plan.validateHeap(p, []HeapCase{tc.good, tc.good}); err == nil {
				t.Error("accepted duplicate IDs")
			}
		})
	}
}

func TestHeapDecode(t *testing.T) {
	for _, input := range []string{
		`{"version":2,"cases":[{"id":"bad"}]}`,
		`{"version":1,"cases":[]}`,
		`{"version":1,"cases":[{"id":"a","windows":[{"address":42}]}]}`,
		`{"version":1,"cases":[{"id":"a","objects":[[{"ref":1}]]}]}`,
		`{"version":1,"cases":[{"id":"a"}]} {}`,
	} {
		if _, err := DecodeHeapCases([]byte(input)); err == nil {
			t.Errorf("accepted %s", input)
		}
	}
}
