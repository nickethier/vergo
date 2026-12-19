package core_test

import (
	"os"
	"path/filepath"
	"slices"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/testutil"
)

func storageHelperFixture(t *testing.T) string {
	t.Helper()
	dir := t.TempDir()
	for name, source := range map[string]string{
		"go.mod": testutil.GoMod("example.org/windows"),
		"windows.go": `package windows
 type Frame []uint64
 func move[S ~[]uint64](n int, src, dst S, low int) S {
  copy(dst[low:],src)
  return dst[:n]
 }
 func Shift(x Frame) Frame {
  y:=make(Frame,len(x))
  copy(y,x)
  return move(len(x),y[:],y,1)
 }
 func cut(n int, x Frame) Frame { return x[1:n:n] }
 func View(x Frame) Frame { return cut(len(x),x) }
 func update(src,dst Frame) Frame {copy(dst,src);return dst}
 func Private(x Frame) Frame {
  y:=make(Frame,len(x))
  return update(x,y[1:])
 }
 func Borrow(x Frame) Frame {return update(x,x[1:])}
 `,
		"windows_test.go": `package windows
 import("fmt";"testing";"strconv";"encoding/json")
 func TestNativeStorage(t *testing.T){
 for name,fn:=range map[string]func(Frame)Frame{"Shift":Shift,"View":View,"Private":Private}{
 x:=Frame{2,3,5,7}
 y:=fn(x)
 type window struct{Data,Spare Frame;Origin,Offset int}
 out:=window{y,y[len(y):cap(y)],0,0}
 for i:=range x{if &x[i]==&y[0]{out.Origin=1}}
 // Both views have a one-cell prefix. The returned value is nonempty.
 if name!="Shift"{out.Offset=1}
 b,err:=json.Marshal(struct{Name string; In []window;Out window}{name,[]window{{Data:x,Origin:1}},out})
 if err!=nil{t.Fatal(err)}
 fmt.Printf("storage/%d %s\n",strconv.IntSize,b)
 }
 }
 `,
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(source), 0600); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}

func TestStorageHelperBindings(t *testing.T) {
	dir := storageHelperFixture(t)
	storageOracle(t, dir, map[string]int{"Shift": 1, "View": 1, "Private": 1})
	if _, err := core.Load(dir, ".", "Borrow"); err == nil {
		t.Fatal("helper upgraded a borrowed window to writable storage")
	}
}

func TestStorageHelperMetadata(t *testing.T) {
	dir := storageHelperFixture(t)
	p := evalLoad(t, dir, ".", "Shift")
	if p.StorageTypeArity == nil || *p.StorageTypeArity != 1 || !slices.Equal(p.TypeArgs, []string{"example.org/windows.Frame"}) {
		t.Fatalf("lost helper arguments: %v", p.TypeArgs)
	}
	p.TypeArgs = []string{"S"}
	if core.Validate(p) == nil {
		t.Fatal("unresolved parameter")
	}
	p.TypeArgs = nil
	if core.Validate(p) == nil {
		t.Fatal("missing instantiation")
	}
	q := evalLoad(t, dir, ".", "View")
	if q.InlinedStorage != "example.org/windows.cut" || q.StorageTypeArity == nil || *q.StorageTypeArity != 0 || len(q.TypeArgs) != 0 {
		t.Fatal("ordinary helper receipt")
	}
	q.StorageTypeArity = nil
	if core.Validate(q) == nil {
		t.Fatal("ambiguous legacy metadata")
	}
	old := evalLoad(t, deleteFixture, ".", "Delete")
	old.StorageTypeArity = nil
	if err := core.Validate(old); err != nil {
		t.Fatal(err)
	}
}
