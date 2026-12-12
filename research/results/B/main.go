// Command frontend measures the distance from typed source and SSA to a proof model.
// The emitted representation is diagnostic. Only scalar Fits has a full serialization.
package main

import (
	"encoding/json"
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"os"
	"strings"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

type Op struct {
	Kind     string
	Def      string   `json:",omitempty"`
	Type     string   `json:",omitempty"`
	Operands []string `json:",omitempty"`
	Pos      string   `json:",omitempty"`
}
type Edge struct {
	Target    int
	Arguments []string
}
type Block struct {
	ID     int
	Params []Op
	Ops    []Op
	Edges  []Edge
}
type Function struct {
	Name, Signature string
	Inputs          []string
	TypedSource     []string
	Blocks          []Block
}

func pos(p *packages.Package, x token.Pos) string {
	if !x.IsValid() {
		return ""
	}
	l := p.Fset.Position(x)
	return fmt.Sprintf("%d:%d", l.Line, l.Column)
}
func ref(v ssa.Value) string {
	if v == nil {
		return "_"
	}
	if c, ok := v.(*ssa.Const); ok {
		return c.String()
	}
	return v.Name()
}
func typeOf(t types.Type) string {
	return types.TypeString(t, func(p *types.Package) string { return p.Name() })
}
func dump(p *packages.Package, d *ast.FuncDecl, f *ssa.Function, bits int) {
	out := Function{Name: f.Name(), Signature: typeOf(f.Signature)}
	for _, arg := range f.Params {
		out.Inputs = append(out.Inputs, ref(arg)+":"+typeOf(arg.Type()))
	}
	ast.Inspect(d.Body, func(n ast.Node) bool {
		if e, ok := n.(ast.Expr); ok {
			if typ := p.TypesInfo.TypeOf(e); typ != nil {
				out.TypedSource = append(out.TypedSource, fmt.Sprintf("%s-%s %T %s", pos(p, e.Pos()), pos(p, e.End()), e, typeOf(typ)))
			}
		}
		return true
	})
	count, missing, phi, checks, rejected := 0, 0, 0, 0, 0
	for _, b := range f.Blocks {
		dst := Block{ID: b.Index}
		for _, inst := range b.Instrs {
			count++
			op := Op{Kind: strings.TrimPrefix(fmt.Sprintf("%T", inst), "*ssa."), Pos: pos(p, inst.Pos())}
			if op.Pos == "" {
				missing++
			}
			if v, ok := inst.(ssa.Value); ok {
				op.Def = ref(v)
				op.Type = typeOf(v.Type())
			}
			switch t := inst.(type) {
			case *ssa.Phi:
				phi++
				dst.Params = append(dst.Params, op)
				continue
			case *ssa.BinOp:
				op.Kind = t.Op.String()
				if t.Op == token.QUO {
					checks++
				}
			case *ssa.UnOp:
				op.Kind = t.Op.String()
				if t.Op == token.MUL {
					checks++
				}
				if t.Op == token.ARROW {
					rejected++
					fmt.Fprintf(os.Stderr, "%s:%s unsupported receive (%s)\n", f.Name(), op.Pos, t.Op)
				}
			case *ssa.IndexAddr, *ssa.MakeSlice:
				checks++
			case *ssa.Call:
				if c, ok := t.Call.Value.(*ssa.Builtin); ok && c.Name() == "append" {
					checks++
				}
			case *ssa.FieldAddr:
				op.Kind += fmt.Sprint(t.Field)
			case *ssa.Field:
				op.Kind += fmt.Sprint(t.Field)
			}
			for _, v := range inst.Operands(nil) {
				op.Operands = append(op.Operands, ref(*v))
			}
			dst.Ops = append(dst.Ops, op)
		}
		for _, s := range b.Succs {
			e := Edge{Target: s.Index}
			for i, pred := range s.Preds {
				if pred == b {
					for _, ins := range s.Instrs {
						ph, ok := ins.(*ssa.Phi)
						if !ok {
							break
						}
						e.Arguments = append(e.Arguments, ref(ph.Edges[i]))
					}
				}
			}
			dst.Edges = append(dst.Edges, e)
		}
		out.Blocks = append(out.Blocks, dst)
	}
	fmt.Printf("%s,%d,%d,%d,%d,%d,%d,%d,%d\n", f.Name(), bits, len(out.TypedSource), len(out.Blocks), count, phi, missing, checks, rejected)
	if bits == 64 && rejected == 0 {
		data, err := json.Marshal(out)
		must(err)
		must(os.WriteFile(os.Args[2]+"/"+f.Name()+".json", append(data, '\n'), 0644))
	}
}
func must(e error) {
	if e != nil {
		panic(e)
	}
}
func main() {
	fmt.Println("name,int_bits,typed_expressions,blocks,instructions,phi,missing_pos,check_sites,unsupported_receive")
	for _, arch := range []string{"amd64", "386"} {
		cfg := &packages.Config{Mode: packages.LoadSyntax, Dir: os.Args[1], Env: append(os.Environ(), "GOARCH="+arch, "GOOS=linux", "CGO_ENABLED=0")}
		pkgs, err := packages.Load(cfg, ".")
		must(err)
		if len(pkgs) != 1 || packages.PrintErrors(pkgs) != 0 {
			panic("invalid fixture package")
		}
		p := pkgs[0]
		prog, sp := ssautil.Packages(pkgs, ssa.SanityCheckFunctions)
		prog.Build()
		bits := int(p.TypesSizes.Sizeof(types.Typ[types.Int]) * 8)
		for _, file := range p.Syntax {
			for _, decl := range file.Decls {
				if fn, ok := decl.(*ast.FuncDecl); ok {
					dump(p, fn, sp[0].Func(fn.Name.Name), bits)
				}
			}
		}
	}
}
