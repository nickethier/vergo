package core_test

import (
	"encoding/json"
	"os"
	"path/filepath"
	"reflect"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

func nestedReceiverFixture(t *testing.T) string {
	t.Helper()
	dir := receiverFixture(t)
	const source = `package probe
type Inner struct { Page, Seq uint64 }
type Other struct { Page, Seq uint64 }
type Outer struct { Root Inner; ID uint64; Tag uint32 }
func (m *Outer) Known() bool { return m.ID != 0xffffffffffffffff }
func (m *Outer) Advance(){ m.ID++ }
func (m *Outer) Set(v Inner){ m.Root=v }
func (m *Outer) Convert(v Other){ m.Root=Inner(v) }
func (m *Outer) Indirect(v *Inner){ m.Root=*v }
func (m *Outer) Ignore(v Inner){ m.ID++ }
func (m *Outer) Escape() *Inner { return &m.Root }
func (m *Outer) Partial(){ m.Root.Seq++ }
func (m *Outer) Copy(){ old:=m.Root; old.Page++; m.Root=old; m.Root.Seq=m.Root.Page }
func (m *Outer) EscapeNested() *uint64 { m.Root.Seq++; return &m.Root.Page }
func (m *Outer) Compare(){ if &m.Root.Page == &m.Root.Seq { m.ID++ } }
type Hidden struct { Ptr *uint64 }
type Bad struct { Safe Inner; Hidden Hidden; ID uint64 }
func (m *Bad) Value() uint64 {return m.ID}
func (m *Bad) Change(v Inner){m.Safe=v}
func (m *Bad) Follow() uint64 {return *m.Hidden.Ptr}
func (m *Bad) Replace(v Hidden){m.Hidden=v}
type Anonymous struct { Inner struct { ID uint64 }; OK bool }
func (m *Anonymous) Valid() bool {return m.OK}
func (m *Anonymous) Read() uint64 {return m.Inner.ID}
`
	if err := os.WriteFile(filepath.Join(dir, "outer.go"), []byte(source), 0600); err != nil {
		t.Fatal(err)
	}
	return dir
}

func TestNestedReceiver(t *testing.T) {
	dir := nestedReceiverFixture(t)
	for _, arch := range []string{"amd64", "386"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			ps, err := core.LoadRoots(dir, ".", []string{"Outer.Known", "Outer.Advance", "Outer.Set", "Outer.Ignore", "Outer.Partial", "Outer.Copy", "Outer.Convert"})
			if err != nil {
				t.Fatal(err)
			}
			for _, p := range ps {
				if _, err := core.Render(p, "auto"); err != nil {
					t.Fatal(err)
				}
			}
			for _, id := range []uint64{0, 1, 1 << 32, ^uint64(0) - 1, ^uint64(0)} {
				outer := func(root core.Value, n uint64) core.Value {
					return core.Value{Fields: []core.Value{root, {Word: n}, {Word: 11}}}
				}
				input := outer(fields(7, 9), id)
				replacement := fields(0, 23)
				for i, want := range []core.Value{{Word: bitWord(id != ^uint64(0))}, outer(fields(7, 9), id+1), outer(fields(0, 23), id), outer(fields(7, 9), id+1), outer(fields(7, 10), id), outer(fields(8, 8), id), outer(replacement, id)} {
					args := []core.Value{input}
					if len(ps[i].Inputs) == 2 {
						args = append(args, replacement)
					}
					got, err := core.Eval(ps[i], args)
					if err != nil || !reflect.DeepEqual(got, []core.Value{want}) {
						t.Fatalf("%s(%d): %+v %v, want %+v", ps[i].Function, id, got, err, want)
					}
				}
			}
		})
	}
}

func TestNestedReceiverBoundary(t *testing.T) {
	dir := nestedReceiverFixture(t)
	for _, name := range []string{"Outer.Indirect", "Outer.Escape", "Outer.EscapeNested", "Outer.Compare", "Bad.Follow", "Anonymous.Read"} {
		if _, err := core.LoadMemory(dir, ".", name); err == nil {
			t.Errorf("accepted %s", name)
		}
	}
	// The same structs are fine while their unsupported fields stay unused.
	for _, name := range []string{"Bad.Value", "Bad.Change", "Bad.Replace", "Anonymous.Valid"} {
		if _, err := core.Load(dir, ".", name); err != nil {
			t.Error(err)
		}
	}
	p, err := core.Load(dir, ".", "Outer.Set")
	if err != nil {
		t.Fatal(err)
	}
	data, err := json.Marshal(p)
	if err != nil {
		t.Fatal(err)
	}
	inner := p.Inputs[1]
	for name, change := range map[string]func(*core.Program){
		"reference in child":   func(q *core.Program) { q.Records[inner].Fields[0].Type = "error" },
		"anonymous child":      func(q *core.Program) { v := q.Records[inner]; v.Name = ""; q.Records[inner] = v },
		"wrong child identity": func(q *core.Program) { v := q.Records[inner]; v.Name = "Other"; q.Records[inner] = v },
		"same layout different argument": func(q *core.Program) {
			v := q.Records[inner]
			v.Name = "Other"
			q.Inputs[1] = "record:probe.Other"
			q.Records[q.Inputs[1]] = v
		},
		"copy instead of replacement": func(q *core.Program) {
			e := &core.Expr{Op: "field", Type: inner, Args: []*core.Expr{{Op: "arg", Type: q.Inputs[0]}}}
			q.ReceiverStores[0].Value = e
			q.Entry.Values[0].Args[0] = e
		},
	} {
		t.Run(name, func(t *testing.T) {
			var q core.Program
			if err := json.Unmarshal(data, &q); err != nil {
				t.Fatal(err)
			}
			if err := core.Validate(&q); err != nil {
				t.Fatal(err)
			}
			change(&q)
			if err := core.Validate(&q); err == nil {
				t.Fatal("accepted corrupted snapshot")
			}
		})
	}
}
