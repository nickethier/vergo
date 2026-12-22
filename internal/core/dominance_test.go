package core_test

import (
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

func TestCheckDominanceRoundTrip(t *testing.T) {
	dir := computedStoreFixture(t)
	const src = `package probe
func Plus(a,b int) int { return a+b }
func Divide(a,b int) int { return a/b }
func ForwardPlus(a,b int) int { return Plus(a,b) }
func Byte(x []byte) byte { return x[0] }
func Twice(x []byte) byte { return Byte(x)+Byte(x) }
func AtTwice(x []uint64,i int) uint64 { return At(x,i)+At(x,i) }
func At(x []uint64,i int) uint64 { return x[i] }
func LeftRight(a,b int, flag bool) int { if flag {return a/b}; return a/b }
`
	if err := os.WriteFile(filepath.Join(dir, "dominance.go"), []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	for _, name := range []string{"Plus", "Divide", "ForwardPlus", "Byte", "Twice", "AtTwice", "Change", "LeftRight"} {
		t.Run(name, func(t *testing.T) {
			p, err := core.Load(dir, ".", name)
			if err != nil {
				t.Fatal(err)
			}
			original, abi, err := core.RenderWithInterface(p, "auto")
			if err != nil {
				t.Fatal(err)
			}
			data, err := json.Marshal(p)
			if err != nil {
				t.Fatal(err)
			}
			var q core.Program
			if err = json.Unmarshal(data, &q); err != nil {
				t.Fatal(err)
			}
			core.RestoreInputNames(&q, p)
			restored, boundary, err := core.RenderWithInterface(&q, "auto")
			if err != nil {
				t.Fatal(err)
			}
			if original != restored || !reflect.DeepEqual(abi, boundary) {
				t.Fatal("render changed after JSON round trip")
			}
			switch name {
			case "Twice", "AtTwice":
				calls := q.Entry.Checks
				if len(calls) != 2 || calls[0].Site == calls[1].Site || calls[0].ID != calls[1].ID {
					t.Fatal("lost call occurrence identity")
				}
				args := []core.Value{{Slice: []uint64{7}}}
				if name == "AtTwice" {
					args = append(args, core.Value{})
				}
				if got, err := core.Eval(&q, args); err != nil || got[0].Word != 14 {
					t.Fatalf("got %v, %v", got, err)
				}
				if _, err := exec.LookPath("lean"); err == nil {
					if _, out, err := check.Run(restored + pageOracleAudit); err != nil {
						t.Fatalf("restored agreement: %v %.1200s", err, out)
					}
				}
				saved := calls[1].Site
				calls[1].Site = calls[0].Site
				if core.Validate(&q) == nil {
					t.Fatal("accepted duplicate call site")
				}
				// Change the declaration and every use together. Dominance
				// alone would accept this gap in the canonical site order.
				calls[1].Site = saved + 1
				q.Entry.Values[0].Args[1].Site = saved + 1
				if core.Validate(&q) == nil {
					t.Fatal("accepted skipped call site")
				}
				calls[1].Site = saved
				q.Entry.Values[0].Args[1].Site = saved
				q.Entry.Checks = calls[:1]
			case "LeftRight":
				q.Entry.No.Checks = nil // the opposite branch has the identical operation
			case "ForwardPlus":
				q.Entry.Values[0].Args[0].ID = 1 // site alone cannot establish dominance
			default:
				q.Entry.Checks = nil
			}
			if err := core.Validate(&q); err == nil {
				t.Fatal("accepted a use without its dominating check")
			}
		})
	}
}
