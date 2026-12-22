package fields

import (
	"encoding/json"
	"fmt"
	"slices"
	"strconv"
	"testing"
)

type state struct {
	Input []int
	Pos   int
	Stack []int
	Seen  []int
}

type row struct {
	Name          string
	Before, After state
	Arg           int
	Out           uint64
	Panic         bool
}

func ints[E ~byte | ~uint16](xs []E) []int {
	out := make([]int, len(xs))
	for i, x := range xs {
		out[i] = int(x)
	}
	return out
}

func observe(l *Lexer) state {
	return state{ints([]byte(l.input)), l.pos, ints(l.stack), ints(l.seen[:])}
}

func panics(f func()) (failed bool) {
	defer func() { failed = recover() != nil }()
	f()
	return false
}

func show(t *testing.T, r any) {
	data, err := json.Marshal(r)
	if err != nil {
		t.Fatal(err)
	}
	fmt.Printf("fields/%d %s\n", strconv.IntSize, data)
}

// TestNativeFields prints compiled Go observations for the differential test
// in internal/core.
func TestNativeFields(t *testing.T) {
	calls := map[string]func(*Lexer, int) uint64{
		"Lexer.Next": func(l *Lexer, _ int) uint64 { return uint64(l.Next()) },
		"Lexer.Top":  func(l *Lexer, _ int) uint64 { return uint64(l.Top()) },
		"Lexer.Mark": func(l *Lexer, i int) uint64 { return uint64(l.Mark(i)) },
	}
	for _, l := range []Lexer{
		{},
		{input: "a\xff", stack: []byte{}, seen: [4]uint16{1, 2, 3, 65535}},
		{input: "a\xff", pos: 1, stack: []byte{7}, seen: [4]uint16{65535, 0, 0, 9}},
		{input: "é", pos: 2, stack: []byte{7, 0, 200}},
		{input: "abc", pos: -1, stack: []byte{1, 2}},
	} {
		for _, arg := range []int{-1, 0, 3, 4} {
			for name, call := range calls {
				if arg != 0 && name != "Lexer.Mark" {
					continue
				}
				after := l
				after.stack = slices.Clone(l.stack)
				r := row{Name: name, Before: observe(&l), Arg: arg}
				r.Panic = panics(func() { r.Out = call(&after, arg) })
				r.After = observe(&after)
				show(t, r)
			}
		}
	}
	for _, a := range []Label{{}, {name: "a", tag: [2]byte{1, 2}}, {name: "a", tag: [2]byte{1, 3}}, {name: "ab", tag: [2]byte{1, 2}}} {
		for _, b := range []Label{{}, {name: "a", tag: [2]byte{1, 2}}} {
			out := uint64(0)
			if a.Same(b) {
				out = 1
			}
			show(t, map[string]any{"Name": "Label.Same", "Out": out, "Labels": [][]int{ints([]byte(a.name)), ints(a.tag[:]), ints([]byte(b.name)), ints(b.tag[:])}})
		}
		for _, i := range []int{-1, 0, 1, 2} {
			var after Label
			failed := panics(func() { after = a.Retag(i, 9) })
			show(t, map[string]any{"Name": "Label.Retag", "Arg": i, "Panic": failed, "Labels": [][]int{ints([]byte(a.name)), ints(a.tag[:]), ints([]byte(after.name)), ints(after.tag[:])}})
		}
	}
}

// TestSharedMemory shows why the model rejects a write to an array beside a
// slice of the same element type. It would keep the old contents of the slice.
func TestSharedMemory(t *testing.T) {
	var b Buffer
	b.Attach()
	b.Put(5)
	if b.data[0] != 5 {
		t.Fatal("the slice does not share memory with the array")
	}
	if got := b.Copied(9); got != 14 {
		t.Fatalf("a write to a copy reached the original: %d", got)
	}
}
