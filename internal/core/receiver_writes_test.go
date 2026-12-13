package core_test

import (
	"encoding/json"
	"os"
	"path/filepath"
	"reflect"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

func writableFixture(t *testing.T) string {
	t.Helper()
	dir := receiverFixture(t)
	const src = `package probe
type Pair struct { A,B uint64 }
func (p *Pair) Update(x uint64) {
 before:=p.A
 p.A=x
 p.B=p.A+before
 p.A++
}
func (p *Pair) Set(x uint64){p.B=x}
func (p *Pair) BadCall(){ p.Set(0) }
func (p *Pair) Branch(){ if p!=nil { p.A++ } }
func (p *Pair) Empty(){}
var escaped *uint64
func (p *Pair) Escape(){ p.A++; escaped=&p.A }
func (p *Pair) Indirect(x *uint64){ *x=p.A }
func (p *Pair) Swap(){ p.A,p.B=p.B,p.A }
`
	if err := os.WriteFile(filepath.Join(dir, "pair.go"), []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	return dir
}

func TestWritableReceiverSnapshots(t *testing.T) {
	dir := writableFixture(t)
	for _, arch := range []string{"amd64", "386"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			ps, err := core.LoadRoots(dir, ".", []string{"Pair.Update", "Pair.Swap"})
			if err != nil {
				t.Fatal(err)
			}
			p := ps[0]
			if !p.WritableReceiver || p.ReadOnlyReceiver || p.Writable || len(p.ReceiverStores) != 3 {
				t.Fatal("missing receiver updates")
			}
			_, plan, err := core.RenderWithInterface(p, "auto")
			if err != nil || !plan.WritableReceiver {
				t.Fatalf("render: %+v %v", plan, err)
			}
			for _, x := range []uint64{0, 3, ^uint64(0)} {
				got, err := core.Eval(p, []core.Value{fields(7, 9), {Word: x}})
				if err != nil || !reflect.DeepEqual(got, []core.Value{fields(x+1, x+7)}) {
					t.Fatalf("update %d: %+v %v", x, got, err)
				}
			}
			got, err := core.Eval(ps[1], []core.Value{fields(7, 9)})
			if err != nil || !reflect.DeepEqual(got, []core.Value{fields(9, 7)}) {
				t.Fatalf("swap: %+v %v", got, err)
			}
		})
	}
}

func TestWritableReceiverBoundary(t *testing.T) {
	dir := writableFixture(t)
	for _, name := range []string{"BadCall", "Branch", "Empty", "Escape", "Indirect"} {
		if _, err := core.Load(dir, ".", "Pair."+name); err == nil {
			t.Errorf("accepted %s", name)
		}
	}
	p, err := core.Load(dir, ".", "Pair.Set")
	if err != nil {
		t.Fatal(err)
	}
	data, err := json.Marshal(p)
	if err != nil {
		t.Fatal(err)
	}
	for name, change := range map[string]func(*core.Program){
		"lost effect":   func(p *core.Program) { p.WritableReceiver = false },
		"lost stores":   func(p *core.Program) { p.ReceiverStores = nil },
		"wrong field":   func(p *core.Program) { p.ReceiverStores[0].Field = 0 },
		"wrong width":   func(p *core.Program) { p.ReceiverStores[0].Value.Type = "uint32" },
		"wrong result":  func(p *core.Program) { v := p.Entry.Values[0]; v.Args[1] = v.Args[0] },
		"mixed domains": func(p *core.Program) { p.ReadOnlyReceiver = true },
		"wrong owner":   func(p *core.Program) { p.Function = "Other.Set" },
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
				t.Fatal("accepted corrupt receiver IR")
			}
		})
	}
}
