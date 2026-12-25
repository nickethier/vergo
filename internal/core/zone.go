package core

import (
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// Only equality and copying are exposed for the interned netip address detail.
// Distinct zone handles receive distinct tokens. The abstraction assumes the
// zero handle and the two different Make results are immutable, stable, and
// pairwise distinct. Verify those invariants structurally from the loaded SSA
// package rather than pinning a single stdlib file hash.
const zoneType = "netip.zone"

func zoneHandle(t types.Type) bool {
	return zoneHandleIn(t, "net/netip")
}

func zoneHandleIn(t types.Type, pkgPath string) bool {
	n, ok := t.(*types.Named)
	if !ok || n.Obj().Pkg() == nil || n.Obj().Pkg().Path() != "unique" || n.Obj().Name() != "Handle" || n.TypeArgs().Len() != 1 {
		return false
	}
	detail, ok := n.TypeArgs().At(0).(*types.Named)
	if !ok || detail.Obj().Pkg() == nil || detail.Obj().Pkg().Path() != pkgPath || detail.Obj().Name() != "addrDetail" || detail.Obj().Parent() != detail.Obj().Pkg().Scope() {
		return false
	}
	_, isStruct := detail.Underlying().(*types.Struct)
	return isStruct && types.Comparable(detail)
}

func (l *lowering) zoneRead(op *ssa.UnOp) *Expr {
	g, ok := op.X.(*ssa.Global)
	if !ok || g.Pkg == nil || g.Pkg.Pkg.Path() != "net/netip" || l.p.Package != "net/netip" || !zoneHandle(op.Type()) {
		return nil
	}
	tokenVal, ok := map[string]string{"z0": "0", "z4": "1", "z6noz": "2"}[g.Name()]
	if !ok {
		return nil
	}
	if !l.verifyZoneSentinels(g.Pkg) {
		return nil
	}
	return &Expr{Op: "const", Type: zoneType, Value: tokenVal}
}

func (l *lowering) verifyZoneSentinels(pkg *ssa.Package) bool {
	if l.zoneChecked == nil {
		l.zoneChecked = make(map[*ssa.Package]bool)
	}
	if ok, seen := l.zoneChecked[pkg]; seen {
		return ok
	}
	ok := verifyZonePackage(pkg, "net/netip")
	l.zoneChecked[pkg] = ok
	return ok
}

// verifyZonePackage checks that pkg declares immutable sentinel globals z0, z4,
// and z6noz of type unique.Handle[addrDetail], where z0 remains the zero handle
// and z4/z6noz are unconditionally initialized in init from unique.Make with
// distinct constant addrDetail values.
func verifyZonePackage(pkg *ssa.Package, pkgPath string) bool {
	if pkg == nil || pkg.Pkg == nil || pkg.Pkg.Path() != pkgPath {
		return false
	}
	z0 := pkg.Var("z0")
	z4 := pkg.Var("z4")
	z6noz := pkg.Var("z6noz")
	if z0 == nil || z4 == nil || z6noz == nil {
		return false
	}
	sentinels := map[*ssa.Global]string{z0: "z0", z4: "z4", z6noz: "z6noz"}
	var detailStruct *types.Struct
	for g := range sentinels {
		ptr, ok := g.Type().(*types.Pointer)
		if !ok || !zoneHandleIn(ptr.Elem(), pkgPath) {
			return false
		}
		if detailStruct == nil {
			detail := ptr.Elem().(*types.Named).TypeArgs().At(0).(*types.Named)
			detailStruct = detail.Underlying().(*types.Struct)
		}
	}

	initFn := pkg.Func("init")
	initStart := initStartBlock(initFn)
	if initStart == nil {
		return false
	}

	stores := make(map[*ssa.Global][]*ssa.Store, 3)
	for _, fn := range packageFunctions(pkg) {
		for _, b := range fn.Blocks {
			for _, inst := range b.Instrs {
				for _, op := range inst.Operands(nil) {
					if op == nil || *op == nil {
						continue
					}
					g, ok := (*op).(*ssa.Global)
					if !ok {
						continue
					}
					if _, tracked := sentinels[g]; !tracked {
						continue
					}
					if unop, ok := inst.(*ssa.UnOp); ok && unop.Op == token.MUL && unop.X == g {
						continue
					}
					if fn == initFn && b == initStart {
						if st, ok := inst.(*ssa.Store); ok && st.Addr == g && st.Val != g && g != z0 {
							stores[g] = append(stores[g], st)
							continue
						}
					}
					return false
				}
			}
		}
	}

	if len(stores[z0]) != 0 || len(stores[z4]) != 1 || len(stores[z6noz]) != 1 {
		return false
	}
	v4, ok := uniqueMakeDetail(stores[z4][0].Val, pkgPath)
	if !ok {
		return false
	}
	v6, ok := uniqueMakeDetail(stores[z6noz][0].Val, pkgPath)
	if !ok {
		return false
	}
	return !equalDetailFields(detailStruct, v4, v6)
}

func initStartBlock(initFn *ssa.Function) *ssa.BasicBlock {
	if initFn == nil || len(initFn.Blocks) < 2 {
		return nil
	}
	entry := initFn.Blocks[0]
	if len(entry.Instrs) == 0 {
		return nil
	}
	ifInst, ok := entry.Instrs[len(entry.Instrs)-1].(*ssa.If)
	if !ok || len(entry.Succs) != 2 {
		return nil
	}
	guardLoad, ok := ifInst.Cond.(*ssa.UnOp)
	if !ok || guardLoad.Op != token.MUL {
		return nil
	}
	guard, ok := guardLoad.X.(*ssa.Global)
	if !ok || guard.Name() != "init$guard" {
		return nil
	}
	done, start := entry.Succs[0], entry.Succs[1]
	if len(start.Instrs) == 0 || len(done.Instrs) == 0 {
		return nil
	}
	jump, ok := start.Instrs[len(start.Instrs)-1].(*ssa.Jump)
	if !ok || jump.Block().Succs[0] != done {
		return nil
	}
	if _, ok := done.Instrs[len(done.Instrs)-1].(*ssa.Return); !ok {
		return nil
	}
	return start
}

// packageFunctions returns every function that the package declares. It leaves
// out the wrappers of promoted methods, which only call declared ones. Asking
// for a wrapper creates it, and that can make the SSA builder fail on a package
// it has not built yet.
func packageFunctions(pkg *ssa.Package) []*ssa.Function {
	seen := make(map[*ssa.Function]bool)
	var out []*ssa.Function
	var visit func(*ssa.Function)
	visit = func(fn *ssa.Function) {
		if fn == nil || seen[fn] {
			return
		}
		seen[fn] = true
		out = append(out, fn)
		for _, anon := range fn.AnonFuncs {
			visit(anon)
		}
	}
	for _, name := range slices.Sorted(maps.Keys(pkg.Members)) {
		switch m := pkg.Members[name].(type) {
		case *ssa.Function:
			visit(m)
		case *ssa.Type:
			if named, ok := types.Unalias(m.Type()).(*types.Named); ok {
				for method := range named.Methods() {
					visit(pkg.Prog.FuncValue(method))
				}
			}
		}
	}
	return out
}

func uniqueMakeDetail(val ssa.Value, pkgPath string) (map[int]constant.Value, bool) {
	call, ok := val.(*ssa.Call)
	if !ok || call.Call.IsInvoke() || len(call.Call.Args) != 1 {
		return nil, false
	}
	callee := call.Call.StaticCallee()
	if callee == nil {
		return nil, false
	}
	origin := callee.Origin()
	if origin == nil {
		origin = callee
	}
	if origin.Pkg == nil || origin.Pkg.Pkg.Path() != "unique" || origin.Name() != "Make" {
		return nil, false
	}
	arg := call.Call.Args[0]
	named, ok := arg.Type().(*types.Named)
	if !ok || named.Obj().Pkg() == nil || named.Obj().Pkg().Path() != pkgPath || named.Obj().Name() != "addrDetail" {
		return nil, false
	}

	if c, ok := arg.(*ssa.Const); ok && c.Value == nil {
		return map[int]constant.Value{}, true
	}

	load, ok := arg.(*ssa.UnOp)
	if !ok || load.Op != token.MUL {
		return nil, false
	}
	alloc, ok := load.X.(*ssa.Alloc)
	if !ok || alloc.Referrers() == nil {
		return nil, false
	}
	block := load.Block()
	loadIdx := instrIndex(block, load)
	if loadIdx < 0 {
		return nil, false
	}

	fields := make(map[int]constant.Value)
	for _, ref := range *alloc.Referrers() {
		if ref == load {
			continue
		}
		fa, ok := ref.(*ssa.FieldAddr)
		if !ok || fa.X != alloc || fa.Referrers() == nil || len(*fa.Referrers()) != 1 {
			return nil, false
		}
		st, ok := (*fa.Referrers())[0].(*ssa.Store)
		if !ok || st.Addr != fa || st.Block() != block {
			return nil, false
		}
		if idx := instrIndex(block, st); idx < 0 || idx >= loadIdx {
			return nil, false
		}
		c, ok := st.Val.(*ssa.Const)
		if !ok || c.Value == nil {
			return nil, false
		}
		if _, dup := fields[fa.Field]; dup {
			return nil, false
		}
		fields[fa.Field] = c.Value
	}
	return fields, true
}

func instrIndex(b *ssa.BasicBlock, target ssa.Instruction) int {
	for i, inst := range b.Instrs {
		if inst == target {
			return i
		}
	}
	return -1
}

func equalDetailFields(st *types.Struct, a, b map[int]constant.Value) bool {
	for i := range st.NumFields() {
		va, oka := a[i]
		vb, okb := b[i]
		if !oka && !okb {
			continue
		}
		ft, ok := st.Field(i).Type().Underlying().(*types.Basic)
		if !ok {
			return true
		}
		if !oka {
			va = zeroBasicConst(ft)
		}
		if !okb {
			vb = zeroBasicConst(ft)
		}
		if va == nil || vb == nil {
			return true
		}
		if !constant.Compare(va, token.EQL, vb) {
			return false
		}
	}
	return true
}

func zeroBasicConst(ft *types.Basic) constant.Value {
	switch {
	case ft.Info()&types.IsBoolean != 0:
		return constant.MakeBool(false)
	case ft.Info()&types.IsString != 0:
		return constant.MakeString("")
	case ft.Info()&types.IsInteger != 0:
		return constant.MakeInt64(0)
	default:
		return nil
	}
}
