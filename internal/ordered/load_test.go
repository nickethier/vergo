package ordered

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestOrderedExtraction(t *testing.T) {
	t.Setenv("GOOS", "linux")
	for _, tt := range []struct {
		arch string
		bits int
	}{{"386", 32}, {"amd64", 64}} {
		t.Run(tt.arch, func(t *testing.T) {
			t.Setenv("GOARCH", tt.arch)
			for _, want := range []Program{
				{Package: "slices", Function: "IsSorted", Bits: tt.bits, Result: "bool", LoopTest: ">", Comparator: "cmp.Less", Final: 1},
				{Package: "slices", Function: "Compare", Bits: tt.bits, Result: "int", LoopTest: "<", EndTest: ">=", ReturnTest: "!=", LengthTest: "<", Comparator: "cmp.Compare", Early: 1, Short: -1},
			} {
				got, err := Load(".", "slices", want.Function)
				if err != nil {
					t.Fatal(err)
				}
				if *got != want {
					t.Fatalf("got %+v, want %+v", *got, want)
				}
			}
		})
	}
}

// Mutations of represented parameters must change the program, while
// unsupported effects and mismatched callee bindings must be rejected.
func TestOrderedSourceChanges(t *testing.T) {
	t.Setenv("GOWORK", "off")
	dir := t.TempDir()
	write := func(path, body string) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(dir, path), []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	write("go.mod", "module example.org/ordered\ngo 1.26\n")
	const sorted = `func Sorted(x []uint64) bool {
 for i:=len(x)-1; i>0; i-- {
 a,b:=x[i],x[i-1]
 if cmp.Less(a,b){return false}
 }
 return true
 }`
	const paired = `func Pair(x,y []uint64) int {
 for i,a:=range x {
 if i>=len(y){return 1}
 b:=y[i]
 if c:=cmp.Compare(a,b);c!=0{return c}
 }
 if len(x)<len(y){return -1}
 return 0
 }`
	src := "package fixture\nimport \"cmp\"\nfunc Less[T cmp.Ordered](a,b T)bool{return a>b}\n" + sorted + "\n" + paired + "\n"
	for _, m := range []struct{ fn, name, from, to string }{
		{"Sorted", "Reversed", "a,b)", "b,a)"},
		{"Sorted", "Weakened", "i>0", "i>=0"},
		{"Sorted", "Fake", "cmp.Less", "Less"},
		{"Sorted", "WrongRead", "x[i-1]", "x[i-2]"},
		{"Sorted", "Write", "return false", "x[i]=0; return false"},
		{"Sorted", "Skip", "i--", "i-=2"},
		{"Pair", "Reordered", "a,b)", "b,a)"},
		{"Pair", "SwappedPrefix", "return -1", "return 1"},
		{"Pair", "Strict", "i>=", "i>"},
		{"Pair", "Different", "c!=", "c=="},
		{"Pair", "WrongSlice", "b:=y[i]", "b:=x[i]"},
		{"Pair", "WrongOperand", "a,b)", "a,a+b)"},
	} {
		body := sorted
		if m.fn == "Pair" {
			body = paired
		}
		src += strings.Replace(strings.Replace(body, m.fn, m.name, 1), m.from, m.to, 1) + "\n"
	}
	write("loops.go", src)
	for _, name := range []string{"Sorted", "Pair", "Reversed", "Reordered", "SwappedPrefix", "Strict", "Different"} {
		p, err := Load(dir, ".", name)
		if err != nil {
			t.Fatalf("%s: %v", name, err)
		}
		wantReversed := name == "Reversed" || name == "Reordered"
		if p.ReverseArgs != wantReversed || name == "SwappedPrefix" && p.Short != 1 || name == "Strict" && p.EndTest != ">" || name == "Different" && p.ReturnTest != "==" {
			t.Fatalf("lost mutation: %+v", p)
		}
	}
	for _, name := range []string{"Weakened", "Fake", "WrongRead", "Write", "Skip", "WrongSlice", "WrongOperand"} {
		if p, err := Load(dir, ".", name); err == nil {
			t.Fatalf("accepted %s: %+v", name, p)
		}
	}
}
