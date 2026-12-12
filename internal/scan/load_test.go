package scan

import (
	"os"
	"path/filepath"
	"reflect"
	"testing"
)

func TestScanExtraction(t *testing.T) {
	for _, name := range []string{"Equal", "Index", "Contains", "Min"} {
		t.Run(name, func(t *testing.T) {
			p, err := Load(".", "slices", name)
			if err != nil {
				t.Fatal(err)
			}
			if name == "Contains" && (p.Callee == nil || p.Callee.Function != "Index") {
				t.Fatal("missing Index call")
			}
		})
	}
}

func TestScanLowering(t *testing.T) {
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module scans\ngo 1.26\n"), 0600); err != nil {
		t.Fatal(err)
	}
	const src = `package scans
 func Find(xs []uint64,k uint64)int {for n:=range xs {if xs[n]==k{return n}}; return -1}
 func Counted(xs []uint64,k uint64)int {for i:=0;i<len(xs);i++ {if k==xs[i]{return i}}; return -1}
 func Caller(xs []uint64,k uint64)bool{return Find(xs,k)>=0}
 func Changed(xs []uint64,k uint64)bool{return Find(xs,0)>=0}
 func Dead(xs []uint64,k uint64)int {for n:=range xs {_=xs[n+1];if k==xs[n]{return n}};return -1}
 func Write(xs []uint64,k uint64)int {for n:=range xs {xs[n]=k;if k==xs[n]{return n}};return -1}
 func Extra(xs []uint64,k uint64)int {for n:=range xs {for m:=range xs {if xs[m]==xs[n]{return m}}};return -1}
 func Recursive(xs []uint64,k uint64)int{return Recursive(xs,k)}
 `
	if err := os.WriteFile(filepath.Join(dir, "scan.go"), []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	find, err := Load(dir, ".", "Find")
	if err != nil {
		t.Fatal(err)
	}
	counted, err := Load(dir, ".", "Counted")
	if err != nil {
		t.Fatal(err)
	}
	if !reflect.DeepEqual(find.Step, counted.Step) || !reflect.DeepEqual(find.Entry, counted.Entry) {
		t.Fatal("equivalent scans produced different transitions")
	}
	caller, err := Load(dir, ".", "Caller")
	if err != nil || !reflect.DeepEqual(caller.Callee, find) {
		t.Fatalf("caller mismatch: %v", err)
	}
	for _, name := range []string{"Changed", "Dead", "Write", "Extra", "Recursive"} {
		if _, err := Load(dir, ".", name); err == nil {
			t.Errorf("accepted %s", name)
		}
	}
}
