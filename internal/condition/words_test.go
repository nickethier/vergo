package condition

import (
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/logic"
)

// Compare the lowered expression to typed Go operations in this test binary.
// Pair every positive result with a wrong expected value.
func TestWordRules(t *testing.T) {
	dir := fixture(t, `
func RuleSigned(x int8, n uint64, want int16) bool { return int16(x >> n) == want }
func RuleMix(x int8, y uint16, want uint32) bool { return uint32((uint16(x)*y ^ (^y | 1)) &^ (y & 6)) == want }
func RuleNarrow(x int64, n uint8, want int8) bool {return int8(x << n) == want}
func RuleBool(x int32, y uint32) bool {return x < -3 || (x >= 0 && int32(y) != x)}
func RuleTarget(x int, y uint, z uintptr) bool {return uintptr(uint(x*3+1)-y) == z}
func RulePartial(x uint64,n int) bool {return n < 0 || x>>n == x}
`)
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOOS", "linux")
			t.Setenv("GOARCH", arch)
			t.Setenv("CGO_ENABLED", "0")
			r, err := core.Rules(dir, nil, ".")
			if err != nil || len(r.Rules) != 6 {
				t.Fatalf("%v %+v", err, r.Errors)
			}
			for _, rule := range r.Rules {
				o, _, err := InventoryGoal(rule)
				if rule.Name == "RulePartial" {
					if err == nil {
						t.Fatal("admitted signed shift count")
					}
					continue
				}
				if err != nil {
					t.Errorf("%s: %v", rule.Name, err)
					continue
				}
				o, err = logic.Decode(o.Bytes())
				if err != nil {
					t.Fatal(err)
				}
				check := func(want bool, args ...uint64) {
					t.Helper()
					if got, err := o.Eval(args); err != nil || got != want {
						t.Fatalf("%s(%v) got %v, %v, want %v", rule.Name, args, got, err, want)
					}
				}
				pair := func(a, b, result uint64) {
					t.Helper()
					check(true, a, b, result)
					check(false, a, b, result^1)
				}
				bounds := []uint64{0, 1, 2, 3, 7, 8, 16, 31, 32, 63, 64, 65, 127, 128, 255, 0xffff, 1 << 31, 1<<32 - 1, 1 << 63, ^uint64(0)}
				for _, a := range bounds {
					for _, b := range bounds {
						switch rule.Name {
						case "RuleSigned":
							x := int8(a)
							pair(uint64(uint8(x)), b, uint64(uint16(int16(x>>b))))
						case "RuleMix":
							x, y := int8(a), uint16(b)
							result := uint32((uint16(x)*y ^ (^y | 1)) &^ (y & 6))
							pair(uint64(uint8(x)), uint64(y), uint64(result))
						case "RuleNarrow":
							pair(a, uint64(uint8(b)), uint64(uint8(int8(int64(a)<<uint8(b)))))
						case "RuleBool":
							x, y := int32(a), uint32(b)
							check(x < -3 || (x >= 0 && int32(y) != x), uint64(uint32(a)), uint64(y))
						case "RuleTarget":
							if arch == "386" {
								pair(uint64(uint32(a)), uint64(uint32(b)), uint64(uint32(int32(a)*3+1)-uint32(b)))
							} else {
								pair(a, b, uint64(int64(a)*3+1)-b)
							}
						default:
							t.Fatal(rule.Name)
						}
					}
				}
			}
		})
	}
}
