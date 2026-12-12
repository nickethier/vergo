package transition

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func byteModule(t *testing.T) string {
	t.Helper()
	dir := t.TempDir()
	for file, src := range map[string]string{
		"go.mod": "module test.local/bytes\n\ngo 1.26.0\n",
		"loops.go": `package bytes

// Both branches meet at a phi before the back edge.
func Shift(n, initial uint8) uint8 {
 x := initial + 3
 for i:=uint8(0);i<n;i++ {
  if i < 2 { x+=7 } else { x-=5 }
 }
 return x
}

func Swap(a,b,n uint8) uint8 {
 for n!=0 {
  a,b=b,a
  n--
 }
 return a
}

func Early(n uint8) uint8 {
 for n>0 {
  if n==2 { return n+4 }
  n--
 }
 return n
}

func Drop(n uint8)uint8 {
 var s uint8
 for i:=uint8(0);i<n;i++{s += 0}
 return s
}

type Counter uint8
func Named(n Counter)Counter {for n>0 {n--};return n}
func Nested(n uint8)uint8 {for n>0{for n>2{n--}; n--};return n}
func Plain(n uint8)uint8{return n}
func Call(n uint8)uint8{for n>0{_ = Plain(n); n--};return n}
func Panic(n uint8)uint8{for n>0{_=n/(n-1);n--};return n}
func Multiply(n uint8)uint8{for n>0{n*=2};return n}
func Wide(n uint16)uint8{for n>0{n--};return uint8(n)}
var State uint8
func Effect(n uint8)uint8{for n>0{State++;n--};return n}
`,
	} {
		if err := os.WriteFile(filepath.Join(dir, file), []byte(src), 0600); err != nil {
			t.Fatal(err)
		}
	}
	t.Setenv("GOWORK", "off")
	t.Setenv("GOPACKAGESDRIVER", filepath.Join(dir, "missing-driver"))
	return dir
}

func TestLoadByteSlots(t *testing.T) {
	dir := byteModule(t)
	for _, c := range []struct {
		name   string
		slots  int
		inputs []uint8
		want   uint8
	}{
		{"Shift", 2, []uint8{0, 255}, 2},
		{"Shift", 2, []uint8{4, 255}, 6},
		{"Swap", 3, []uint8{8, 2, 4}, 8},
		{"Swap", 3, []uint8{8, 2, 5}, 2},
		{"Early", 1, []uint8{254}, 6},
	} {
		p, err := Load(dir, ".", c.name)
		if err != nil {
			t.Fatal(err)
		}
		if len(p.Slots) != c.slots || len(p.Inputs) != len(c.inputs) {
			t.Fatalf("%s: wrong header: %+v", c.name, p)
		}
		got, err := Eval(p, c.inputs, 256)
		if err != nil || got != c.want {
			t.Fatalf("%s: got %d, %v, want %d", c.name, got, err, c.want)
		}
	}
}

func TestLoadByteSum(t *testing.T) {
	p, err := Load(".", "../../examples/sum", "Sum8")
	if err != nil {
		t.Fatal(err)
	}
	h := p.Step
	if len(p.Slots) != 2 || h.Kind != "branch" || h.Cond.Kind != "<" || h.Cond.X.Kind != "slot" || h.Cond.X.Index != 1 || h.Cond.Y.Kind != "arg" || h.Yes.Kind != "next" || h.No.Kind != "return" || h.No.Values[0].Kind != "slot" || h.No.Values[0].Index != 0 {
		t.Fatalf("unexpected Sum8 SSA order: %+v", h)
	}
	q, err := Load(byteModule(t), ".", "Drop")
	if err != nil {
		t.Fatal(err)
	}
	for i := range 256 {
		got, err := Eval(p, []uint8{uint8(i)}, 256)
		if err != nil || got != uint8(i*(i-1)/2) {
			t.Fatalf("Sum8(%d) = %d, %v", i, got, err)
		}
	}
	if got, err := Eval(q, []uint8{3}, 256); err != nil || got != 0 {
		t.Fatalf("dropped addition: got %d, %v", got, err)
	}
}

func TestLoadByteRejects(t *testing.T) {
	dir := byteModule(t)
	for _, name := range []string{"Named", "Nested", "Plain", "Call", "Panic", "Multiply", "Wide", "Effect"} {
		if _, err := Load(dir, ".", name); err == nil || !strings.Contains(err.Error(), "loops.go:") {
			t.Errorf("%s: expected positioned error, got %v", name, err)
		}
	}
}
