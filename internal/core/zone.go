package core

import (
	"crypto/sha256"
	"fmt"
	"go/types"
	"os"

	"golang.org/x/tools/go/ssa"
)

// Only equality and copying are exposed for the interned netip address detail.
// Distinct zone handles receive distinct tokens. The abstraction assumes the
// zero handle and the two different Make results are stable and distinct.
// Pin the declarations so a stdlib edit requires a review of that assumption.
const zoneType = "netip.zone"
const netipSource = "dbebdcbfd55f9619d57f55910b2af6240adb84dcd58bc76b9b396e479b91815e"

func zoneHandle(t types.Type) bool {
	n, ok := t.(*types.Named)
	if !ok || n.Obj().Pkg() == nil || n.Obj().Pkg().Path() != "unique" || n.Obj().Name() != "Handle" || n.TypeArgs().Len() != 1 {
		return false
	}
	detail, ok := n.TypeArgs().At(0).(*types.Named)
	return ok && detail.Obj().Pkg() != nil && detail.Obj().Pkg().Path() == "net/netip" && detail.Obj().Name() == "addrDetail" && detail.Obj().Parent() == detail.Obj().Pkg().Scope()
}

func (l *lowering) zoneRead(op *ssa.UnOp) *Expr {
	g, ok := op.X.(*ssa.Global)
	if !ok || g.Pkg == nil || g.Pkg.Pkg.Path() != "net/netip" || l.p.Package != "net/netip" || !zoneHandle(op.Type()) {
		return nil
	}
	token, ok := map[string]string{"z0": "0", "z4": "1", "z6noz": "2"}[g.Name()]
	if !ok {
		return nil
	}
	path := l.f.Prog.Fset.PositionFor(g.Pos(), false).Filename
	data, err := os.ReadFile(path)
	if err != nil || fmt.Sprintf("%x", sha256.Sum256(data)) != netipSource {
		return nil
	}
	return &Expr{Op: "const", Type: zoneType, Value: token}
}
