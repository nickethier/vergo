package core_test

import (
	"errors"
	"os"
	"path/filepath"
	"slices"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

func TestIndexedAccess(t *testing.T) {
	dir := receiverFixture(t)
	const source = `package probe
type Octet byte
type Window []Octet
type Fixed [4]Octet
func (s Window) Sum() Octet {
    var sum Octet
    for _,x:= range s {sum+=x}
    return sum
}
func (a Fixed) Replace(i int) Fixed {
    a, a[i] = Fixed{1,2,3,4}, a[0]
    return a
}
func (a Fixed) Discard(i int) { _ = a[i] }
func (s Window) Store(i int) {s[i]++}
func (a Fixed) Escape(i int) *Octet {return &a[i]}
`
	if err := os.WriteFile(filepath.Join(dir, "indexed.go"), []byte(source), 0600); err != nil {
		t.Fatal(err)
	}
	ps, err := core.LoadRoots(dir, ".", []string{"Window.Sum", "Fixed.Replace", "Fixed.Discard"})
	if err != nil {
		t.Fatal(err)
	}
	args := []core.Value{{Slice: []uint64{255, 2, 3, 4}}, {Word: 2}}
	checkEval(t, ps[0], args[:1], nil, 8)
	got, err := core.Eval(ps[1], args)
	if err != nil || len(got) != 1 || !slices.Equal(got[0].Slice, []uint64{1, 2, 255, 4}) {
		t.Fatalf("store through saved index must update the replacement array: %v, %v", got, err)
	}
	for _, p := range ps[1:] {
		args[1].Word = 4
		if _, err := core.Eval(p, args); !errors.Is(err, core.ErrInvalid) {
			t.Errorf("%s lost bounds check: %v", p.Function, err)
		}
	}
	for _, name := range []string{"Window.Store", "Fixed.Escape"} {
		if _, err := core.Load(dir, ".", name); err == nil {
			t.Errorf("accepted %s", name)
		}
	}
}
