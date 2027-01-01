package core

import (
	"go/token"
	"go/types"
	"slices"
	"testing"
)

func TestCopyDecisions(t *testing.T) {
	p := copyPlan{
		reason: copyReason{lends: true, writes: true, chains: true, orders: true},
		borrow: true, write: true, localOrder: true, sharedOrder: true,
	}
	var tried []string
	for d := range p.decisions {
		if d.skip != "" {
			t.Fatalf("%s skipped: %s", d.name, d.skip)
		}
		tried = append(tried, d.name)
		// The third attempt found a call that is still inside an expression.
		if len(tried) == 3 {
			p.stays = true
		}
	}
	want := []string{"inline local mutations", "lift written slices", "inline and lift",
		"inline expression calls", "inline expression calls and lift",
		"follow returned pointers", "follow returned pointers and lift",
		"independent map order", "map order with shared captures"}
	if !slices.Equal(tried, want) {
		t.Fatalf("copy order: %q", tried)
	}

	// Two identically typed results might be the same pointer. Neither
	// expression inlining nor following returned pointers may split them.
	pkg := types.NewPackage("example.org/p", "p")
	typ := types.NewNamed(types.NewTypeName(token.NoPos, pkg, "S", nil), types.NewStruct(nil, nil), nil)
	result := func() *types.Var { return types.NewVar(token.NoPos, pkg, "", types.NewPointer(typ)) }
	p.results = types.NewTuple(result(), result())
	for d := range p.decisions {
		if blocked := d.skip == "pointer results may alias"; blocked != (d.more.calls || d.more.chains) {
			t.Errorf("%s: %q", d.name, d.skip)
		}
	}
	p.stays = false
	for d := range p.decisions {
		if d.more.calls && d.skip != "no remaining expression call" {
			t.Errorf("%s: wrong first guard %q", d.name, d.skip)
		}
	}
}

func TestCopyEligibility(t *testing.T) {
	for _, tc := range []struct {
		name string
		plan copyPlan
		want string
	}{
		{"owned input", copyPlan{inputs: true, borrow: true}, "inline local mutations"},
		{"chain after store", copyPlan{reason: copyReason{chains: true}, write: true}, "follow returned pointers"},
		{"loop in callee", copyPlan{sharedOrder: true}, "map order with shared captures"},
		{"ordinary loop", copyPlan{reason: copyReason{orders: true}, localOrder: true}, "independent map order"},
		{"write without retry", copyPlan{reason: copyReason{writes: true}}, ""},
		{"store without write", copyPlan{write: true}, ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			var tried []string
			for d := range tc.plan.decisions {
				if d.skip == "" {
					tried = append(tried, d.name)
				}
			}
			if tc.want == "" && len(tried) != 0 || tc.want != "" && !slices.Equal(tried, []string{tc.want}) {
				t.Errorf("tried %q, want %q", tried, tc.want)
			}
		})
	}
}
