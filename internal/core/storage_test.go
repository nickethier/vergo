package core

import (
	"encoding/json"
	"errors"
	"github.com/nickethier/vergo/internal/testutil"
	"os"
	"slices"
	"testing"
)

func TestStorageValidation(t *testing.T) {
	p, err := Load("../../testdata/conformance/m17_storage", ".", "Pgids.Merge")
	if err != nil {
		t.Fatal(err)
	}
	data, _ := json.Marshal(p)
	clone := func() *Program {
		var q Program
		if err := json.Unmarshal(data, &q); err != nil {
			t.Fatal(err)
		}
		return &q
	}
	if err := Validate(clone()); err != nil {
		t.Fatal(err)
	}
	for name, mutate := range map[string]func(*Program){
		"missing allocation check": func(q *Program) { q.Entry.Checks = q.Entry.Checks[:1] },
		"out of order":             func(q *Program) { c := q.Entry.Checks; c[0], c[1] = c[1], c[0] },
		"unchecked head":           func(q *Program) { q.Step.No.No.Checks = nil },
		"foreign check":            func(q *Program) { q.Entry.Checks = append(q.Entry.Checks, q.Entry.Values[0]) },
		"borrowed destination":     func(q *Program) { q.Step.Yes.Values[0].Args[0] = q.Step.Yes.Values[0].Args[1] },
		"aliased owned slots":      func(q *Program) { q.Slots[0] = owned },
		"cycle":                    func(q *Program) { q.Step.No = q.Step },
	} {
		t.Run(name, func(t *testing.T) {
			q := clone()
			mutate(q)
			if Validate(q) == nil {
				t.Fatal("accepted corrupt storage program")
			}
		})
	}
	if _, err := EvalFuel(p, []Value{{Slice: []uint64{1}}, {Slice: []uint64{2}}}, 1); !errors.Is(err, ErrFuel) {
		t.Fatalf("short budget: %v", err)
	}
}

func TestStorageWindowFrame(t *testing.T) {
	p, err := Load("../../testdata/conformance/m17_storage", ".", "Spare")
	if err != nil {
		t.Fatal(err)
	}
	x := []uint64{5, 6, 7, 8}
	r, err := Eval(p, []Value{{Slice: x[1:2:3]}})
	if err != nil {
		t.Fatal(err)
	}
	v := r[0]
	if v.Word != 1 || v.Fields[0].Word != 1 || len(v.Slice) != 1 || cap(v.Slice) != 1 || &v.Slice[0] != &x[2] {
		t.Fatalf("lost backing window: %v", v)
	}
}

func TestStoragePacket(t *testing.T) {
	dir := t.TempDir()
	for k, v := range map[string]string{"go.mod": testutil.GoMod("example.org/packet"), "packet.go": `package packet
 type Frame []uint64
 func Duplicate(x Frame) Frame {
   buf:=make(Frame,len(x),4)
   copy(buf,x)
   return append(buf,buf...)
 }
 func Short(x Frame) Frame { return x[:1:1] }
 func Rewrite(x Frame) Frame {
   buf:=make(Frame,5)
   left,right:=buf[:3],buf[1:4]
   n:=copy(left,x)
   copy(right[1:],left)
   return right[:n]
 }
 func Stale(x Frame) Frame {
   buf:=make(Frame,len(x))
   old:=buf[:]
   copy(buf,x)
   return old
 }
 `} {
		if err := os.WriteFile(dir+"/"+k, []byte(v), 0600); err != nil {
			t.Fatal(err)
		}
	}
	ps, err := LoadRoots(dir, ".", []string{"Duplicate", "Short"})
	if err != nil {
		t.Fatal(err)
	}
	for _, p := range ps {
		if _, err := Render(p, "auto"); err != nil {
			t.Fatal(err)
		}
	}
	r, err := Eval(ps[0], []Value{{Slice: []uint64{3, 4}}})
	if err != nil || !slices.Equal(r[0].Slice, []uint64{3, 4, 3, 4}) || cap(r[0].Slice) != 4 {
		t.Fatal(r, err)
	}
	if _, err := Eval(ps[0], []Value{{Slice: make([]uint64, 5)}}); !errors.Is(err, ErrInvalid) {
		t.Fatal(err)
	}
	if _, err := Eval(ps[1], []Value{{}}); !errors.Is(err, ErrInvalid) {
		t.Fatal(err)
	}
	rewrite, err := Load(dir, ".", "Rewrite")
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct{ input, want []uint64 }{
		{[]uint64{3}, []uint64{0}},
		{[]uint64{3, 4}, []uint64{4, 3}},
		{[]uint64{3, 4, 5, 6}, []uint64{4, 3, 4}},
	} {
		got, err := Eval(rewrite, []Value{{Slice: tc.input}})
		if err != nil || !slices.Equal(got[0].Slice, tc.want) || cap(got[0].Slice) != 4 {
			t.Fatal(got, err)
		}
	}
	p, err := Load(dir, ".", "Stale")
	if err != nil {
		t.Fatal(err)
	}
	if r, err := Eval(p, []Value{{Slice: []uint64{42}}}); err != nil || !slices.Equal(r[0].Slice, []uint64{42}) {
		t.Fatal("stale storage view")
	}
}

func TestStorageObserverValidation(t *testing.T) {
	for name, mutate := range map[string]func(*Node){
		"missing append guard":  func(n *Node) { n.Checks = n.Checks[:len(n.Checks)-1] },
		"different destination": func(n *Node) { r := n.Values[0]; r.Args[0].Args[1] = r.Args[1] },
		"wrong prior root":      func(n *Node) { r := n.Values[0]; r.Args[1] = r.Args[0] },
		"forged ownership":      func(n *Node) { n.Values[0].Args[0].Type = owned },
	} {
		t.Run(name, func(t *testing.T) {
			p, err := Load("../../testdata/conformance/m35_alias", ".", "Watch")
			if err != nil {
				t.Fatal(err)
			}
			mutate(p.Entry)
			if Validate(p) == nil {
				t.Fatal("accepted invalid observer")
			}
			if _, err := Eval(p, []Value{{}}); err == nil {
				t.Fatal("executed invalid observer")
			}
			if _, err := Render(p, "auto"); err == nil {
				t.Fatal("rendered invalid observer")
			}
		})
	}
}

func TestStorageIndexedSnapshots(t *testing.T) {
	dir := t.TempDir()
	for file, src := range map[string]string{"go.mod": testutil.GoMod("example.org/snapshot"), "snapshot.go": `package snapshot
 func Saved(x []uint64) []uint64 {
   y:=make([]uint64,3)
   copy(y,x)
   old:=y[1]
   y[1]=17
   y[0]=old
   return y
 }
 func Borrow(x []uint64) []uint64 { x[1]=8; return x }
 func PastEnd(x []uint64) []uint64 {
   y:=make([]uint64,1,3)
   y[1]=7
   return y
 }
 `} {
		if err := os.WriteFile(dir+"/"+file, []byte(src), 0600); err != nil {
			t.Fatal(err)
		}
	}
	if _, err := Load(dir, ".", "Borrow"); err == nil {
		t.Fatal("accepted borrowed write")
	}
	p, err := Load(dir, ".", "PastEnd")
	if err != nil {
		t.Fatal(err)
	}
	out, err := Execute(p, []Value{{}})
	if err != nil || out.Status != Panicked || !errors.Is(out.Cause, ErrBounds) {
		t.Fatal(out, err)
	}
	p, err = Load(dir, ".", "Saved")
	if err != nil {
		t.Fatal(err)
	}
	x := []uint64{1, 2, 3}
	got, err := Eval(p, []Value{{Slice: x}})
	if err != nil || !slices.Equal(got[0].Slice, []uint64{2, 17, 3}) || !slices.Equal(x, []uint64{1, 2, 3}) {
		t.Fatal(got, x, err)
	}
	// No checked update can be replayed as an unguarded read or write.
	p.Entry.Checks = p.Entry.Checks[:len(p.Entry.Checks)-1]
	if Validate(p) == nil {
		t.Fatal("accepted unchecked indexed store")
	}
}
