package core

import (
	"crypto/sha256"
	"encoding/binary"
	"go/ast"
	"go/types"
	"hash"
	"io"
	"reflect"

	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/types/typeutil"
)

// Vergo makes up to six copies of a function that it cannot model as it is, see
// graph.known. For most functions some of them come out the same, and modeling
// each takes many attempts. A copyPrint says all that the SSA builder and the
// reports can see of a copy, so that a second copy with the print of one that
// failed fails without another attempt.

type copyPrint [sha256.Size]byte

// failedCopy is a copy without a model, and why it has none.
type failedCopy struct {
	fn  *ssa.Function
	err error
}

// copyPrinter makes the prints of the copies for one function. Two prints are
// equal only if the syntax, its positions, the types and the constants are, and if
// both copies use the same objects from outside. The objects that a copy declares
// itself count by the order in which it names them.
type copyPrinter struct {
	types typeutil.Map // gives each type a number
	made  map[types.Object]int
	other map[types.Object]int // the objects from outside the copies
	info  *types.Info
	own   map[*types.Package]bool
	out   hash.Hash
	buf   []byte
}

func (p *copyPrinter) print(c *copier) (out copyPrint) {
	p.made, p.info, p.own, p.out, p.buf = map[types.Object]int{}, c.info, map[*types.Package]bool{}, sha256.New(), p.buf[:0]
	if p.other == nil {
		p.other = map[types.Object]int{}
	}
	p.flags(c.more.flat) // See repeats: the same copy can then have a smaller model.
	for _, of := range c.order {
		p.own[of.pkg] = true
	}
	for _, of := range c.order {
		p.text(of.pkg.Path())
		p.number(len(of.files))
		for _, file := range of.files {
			p.text(c.info.FileVersions[file])
			p.number(len(file.Decls))
			for _, d := range file.Decls {
				p.value(reflect.ValueOf(d))
			}
		}
	}
	p.flush()
	p.out.Sum(out[:0])
	return out
}

func (p *copyPrinter) number(n int) {
	p.buf = binary.AppendVarint(p.buf, int64(n))
	if len(p.buf) > 1<<12 {
		p.flush()
	}
}

func (p *copyPrinter) flush() {
	p.out.Write(p.buf)
	p.buf = p.buf[:0]
}

func (p *copyPrinter) text(s string) {
	p.number(len(s))
	p.flush()
	io.WriteString(p.out, s)
}

func (p *copyPrinter) flags(flags ...bool) {
	n := 0
	for i, set := range flags {
		if set {
			n |= 1 << i
		}
	}
	p.number(n)
}

func (p *copyPrinter) typ(t types.Type) {
	if t == nil {
		p.number(0)
		return
	}
	n, ok := p.types.At(t).(int)
	if !ok {
		n = p.types.Len() + 1
		p.types.Set(t, n)
	}
	p.number(n)
}

// object prints an object of the copy by its number, and any other as the same one.
func (p *copyPrinter) object(o types.Object) {
	if o == nil {
		p.number(0)
		return
	}
	if o.Pkg() == nil || !p.own[o.Pkg()] {
		n, known := p.other[o]
		if !known {
			n = len(p.other)
			p.other[o] = n
		}
		p.number(1)
		p.number(n)
		return
	}
	n, known := p.made[o]
	if known {
		p.number(2 + n)
		return
	}
	n = len(p.made)
	p.made[o] = n
	p.number(2 + n)
	p.text(reflect.TypeOf(o).String())
	p.text(o.Name())
	p.number(int(o.Pos()))
	p.typ(o.Type())
	if f, ok := o.(*types.Func); ok {
		// Identical signatures can differ in the names and in the receiver.
		if recv := f.Signature().Recv(); recv != nil {
			p.object(recv)
		}
		for v := range f.Signature().Params().Variables() {
			p.object(v)
		}
		for v := range f.Signature().Results().Variables() {
			p.object(v)
		}
	}
}

// value prints a part of the syntax tree with all its fields, so that a new kind
// of node needs no change here.
func (p *copyPrinter) value(v reflect.Value) {
	switch v.Kind() {
	case reflect.Interface:
		if v.IsNil() {
			p.number(0)
			return
		}
		p.value(v.Elem())
	case reflect.Pointer:
		if v.IsNil() {
			p.number(0)
			return
		}
		p.text(v.Type().String())
		if n, ok := v.Interface().(ast.Node); ok {
			p.facts(n)
		}
		p.value(v.Elem())
	case reflect.Struct:
		for i := range v.NumField() {
			switch v.Field(i).Interface().(type) {
			case *ast.Object, *ast.Scope, *ast.CommentGroup:
			default:
				p.value(v.Field(i))
			}
		}
	case reflect.Slice:
		if v.IsNil() {
			p.number(0)
			return
		}
		p.number(1 + v.Len())
		for i := range v.Len() {
			p.value(v.Index(i))
		}
	case reflect.String:
		p.text(v.String())
	case reflect.Int:
		p.number(int(v.Int()))
	case reflect.Bool:
		p.flags(v.Bool())
	default:
		panic("unexpected syntax field " + v.Type().String())
	}
}

// facts prints what the type checker says about n.
func (p *copyPrinter) facts(n ast.Node) {
	p.object(p.info.Implicits[n])
	if e, ok := n.(ast.Expr); ok {
		tv, ok := p.info.Types[e]
		p.flags(ok, tv.IsVoid(), tv.IsType(), tv.IsBuiltin(), tv.IsValue(), tv.IsNil(), tv.Addressable(), tv.Assignable(), tv.HasOk(), tv.Value != nil)
		p.typ(tv.Type)
		if tv.Value != nil {
			p.number(int(tv.Value.Kind()))
			p.text(tv.Value.ExactString())
		}
	}
	switch n := n.(type) {
	case *ast.Ident:
		def, defined := p.info.Defs[n]
		p.flags(defined)
		p.object(def)
		p.object(p.info.Uses[n])
		if inst, ok := p.info.Instances[n]; ok {
			p.typ(inst.Type)
			for t := range inst.TypeArgs.Types() {
				p.typ(t)
			}
		}
	case *ast.SelectorExpr:
		if sel := p.info.Selections[n]; sel != nil {
			p.number(1 + int(sel.Kind()))
			p.typ(sel.Recv())
			p.object(sel.Obj())
			p.typ(sel.Type())
			p.flags(sel.Indirect())
			for _, i := range sel.Index() {
				p.number(1 + i)
			}
		}
		p.number(0)
	}
}
