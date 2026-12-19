package conform

import (
	"context"
	"fmt"
	"go/token"
	"strings"

	"github.com/nickethier/vergo/internal/core"
)

// runHeapNative uses one compiled adapter for the validated batch. Cases are
// data only. Pointer equality is observed inside the process and never serialized.
func runHeapNative(ctx context.Context, root string, plan Plan, p *core.Program, cases []HeapCase) ([]HeapObservation, error) {
	if p == nil || !token.IsIdentifier(plan.Function) || plan.Function != p.Function || plan.Receiver {
		return nil, fmt.Errorf("expected a package-level heap function")
	}
	if err := core.Validate(p); err != nil {
		return nil, err
	}
	out, err := nativeBatch[HeapObservation](ctx, root, plan, p.Package, cases, func(pkg string) (string, error) { return heapAdapter(pkg, p) })
	if err != nil {
		return nil, err
	}
	for i, r := range out {
		if r.ID != cases[i].ID {
			return nil, fmt.Errorf("native heap row %d: unexpected ID %q", i, r.ID)
		}
	}
	return out, nil
}

func heapAdapter(pkg string, p *core.Program) (string, error) {
	var b strings.Builder
	fmt.Fprintf(&b, `package %s
import ("encoding/json"; "fmt"; "os"; "testing")
type vergoWindow struct{Object,Offset,Length,Capacity int}
type vergoInput struct{ID string; Objects [][]string; Roots []int; Windows []vergoWindow; Args []string}
type vergoOutput struct{ID string; Results []string; Post [][]string; Window *vergoWindow; Cells []string}
`, pkg)
	b.WriteString(nativeBatchMain)
	b.WriteString(`func vergoInvoke(t *testing.T,c vergoInput)vergoOutput{
 o:=vergoOutput{ID:c.ID}
`)
	if p.HasStorage() {
		b.WriteString(`
 objects:=make([][]uint64,len(c.Objects)+1)
 for i,row:=range c.Objects{
  objects[i+1]=make([]uint64,len(row))
  for j,v:=range row{
   if _,err:=fmt.Sscan(v,&objects[i+1][j]);err!=nil{t.Fatal(err)}
  }
 }
 args:=make([][]uint64,len(c.Windows))
 for i,w:=range c.Windows{
  args[i]=objects[w.Object][w.Offset:w.Offset+w.Length:w.Offset+w.Capacity]
 }
`)
		args := make([]string, len(p.Inputs))
		for i := range args {
			args[i] = fmt.Sprintf("args[%d]", i)
		}
		fmt.Fprintf(&b, "result:=%s(%s)\n", p.Function, strings.Join(args, ","))
		b.WriteString(`
 cells:=result[:cap(result)]
 w:=&vergoWindow{Length:len(result),Capacity:cap(result)}
 // A non-nil zero-capacity result has no addressable cell.
 if result!=nil{w.Object=len(objects)}
 for i,backing:=range objects[1:]{
  row:=make([]string,0,len(backing))
  for j,v:=range backing{
   if len(cells)>0 && &backing[j]==&cells[0]{w.Object=i+1;w.Offset=j}
   row=append(row,fmt.Sprint(v))
  }
  o.Post=append(o.Post,row)
 }
 o.Window=w
 for _,v:=range cells{o.Cells=append(o.Cells,fmt.Sprint(v))}
`)
	} else {
		state, inputs, results := p.SnapshotSignature()
		if state == "" || p.HasMaps() {
			return "", fmt.Errorf("unsupported native heap ABI")
		}
		rec := p.Records[state]
		if !token.IsIdentifier(rec.Name) || state != "record:"+p.Package+"."+rec.Name {
			return "", fmt.Errorf("expected local record for heap roots")
		}
		fmt.Fprintf(&b, "objects:=make([]%s,len(c.Objects)+1)\nfor i,row:=range c.Objects{\n", rec.Name)
		var fields []string
		for i, f := range rec.Fields {
			if !token.IsIdentifier(f.Name) || f.Name == "_" || !heapScalarType(f.Type, p.Bits) {
				return "", fmt.Errorf("unsupported heap field %q", f.Name)
			}
			fmt.Fprintf(&b, "if _,err:=fmt.Sscan(row[%d],(*%s)(&objects[i+1].%s));err!=nil{t.Fatal(err)}\n", i, f.Type, f.Name)
			fields = append(fields, fmt.Sprintf("fmt.Sprint(%s(objects[id].%s))", f.Type, f.Name))
		}
		fmt.Fprintf(&b, "}\nroots:=make([]*%s,len(c.Roots))\nfor i,id:=range c.Roots{if id!=0{roots[i]=&objects[id]}}\n", rec.Name)
		var args, lhs, values []string
		for i := range p.MemoryWidth() {
			args = append(args, fmt.Sprintf("roots[%d]", i))
		}
		for i, typ := range inputs {
			if !heapScalarType(typ, p.Bits) {
				return "", fmt.Errorf("unsupported heap argument %q", typ)
			}
			name := fmt.Sprintf("arg%d", i)
			fmt.Fprintf(&b, "var %s %s\nif _,err:=fmt.Sscan(c.Args[%d],&%s);err!=nil{t.Fatal(err)}\n", name, typ, i, name)
			args = append(args, name)
		}
		for i, typ := range results {
			if !heapScalarType(typ, p.Bits) {
				return "", fmt.Errorf("unsupported heap result %q", typ)
			}
			name := fmt.Sprintf("ret%d", i)
			lhs = append(lhs, name)
			values = append(values, fmt.Sprintf("fmt.Sprint(%s(%s))", typ, name))
		}
		if len(lhs) > 0 {
			fmt.Fprintf(&b, "%s:=", strings.Join(lhs, ","))
		}
		fmt.Fprintf(&b, "%s(%s)\n", p.Function, strings.Join(args, ","))
		if len(values) > 0 {
			fmt.Fprintf(&b, "o.Results=[]string{%s}\n", strings.Join(values, ","))
		}
		// Object zero stays a zero record. It never has a live pointer.
		fmt.Fprintf(&b, "for _,id:=range c.Roots{o.Post=append(o.Post,[]string{%s})}\n", strings.Join(fields, ","))
	}
	b.WriteString("return o\n}\n")
	return b.String(), nil
}

func heapScalarType(t string, bits int) bool {
	width, _ := core.IntegerLayout(t, bits)
	return width != 0 || t == "bool"
}
