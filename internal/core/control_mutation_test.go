package core_test

import (
	"os/exec"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

// Mutate only executable Lean. The original IR, quoted program and
// interpreter stay fixed across both agreement checks.
func TestControlAgreementMutants(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	const audit = "\ntheorem checked : Agreement := validated\n#print axioms checked\n"
	const typeAudit = "\ntheorem checked : True := trivial\n#print axioms checked\n"
	const takeLeft = "(.next ((s0 + 256 - s1) % 256) ((s1 + 1) % 256))"
	const takeRight = "(.next ((s0 + s1) % 256) ((s1 + 1) % 256))"
	const sum = "((x + y) + c)"
	const carry = "(((x &&& y) ||| ((x ||| y) &&& (~~~((x + y) + c)))) >>> (63 : Nat))"
	for _, tc := range []struct {
		name, dir, pkg, fn, kind string
		before, after            string
		probe, want, mutant      string
	}{
		{
			name: "wrong jump argument", dir: "testdata/joins", pkg: ".", fn: "D12", kind: "auto",
			before: "(block12 x 1)", after: "(block12 x 0)", probe: "implementation 0", want: "12", mutant: "0",
		}, {
			name: "lost loop increment", dir: "testdata/guards", pkg: ".", fn: "W", kind: "auto",
			before: "(1 + x1)", after: "(0 + x1)",
			probe: "implementation [9] (indexLimit - 1)", want: "some [2^64 - indexLimit.toNat]", mutant: "some [indexLimit.toNat - 1]",
		}, {
			name: "incorrect map nil test", dir: "testdata/mapresult", pkg: ".", fn: "Copy", kind: "auto",
			before: "if x0 = 0 then", after: "if x0 = 1 then",
			probe: "(implementation 1 0 ⟨false,0,false,0⟩ ⟨false,0,false,0⟩).1.f_Origin", want: "3", mutant: "0",
		}, {
			name: "fixed map order", dir: stableRangeFixture, pkg: ".", fn: "First", kind: "auto",
			before: "if x then true else false", after: "if x then false else false",
			probe: "implementation true", want: "true", mutant: "false",
		}, {
			name: "swapped order payload", dir: stableRangeFixture, pkg: ".", fn: "Order", kind: "auto",
			before: "(0 * 4) % 256) + 1) % 256) * 4) % 256) + 2)", after: "(0 * 4) % 256) + 1) % 256) * 4) % 256) + 3)",
			probe: "implementation 0", want: "27", mutant: "31",
		}, {
			name: "wrong recursive phase", dir: tailFixture, pkg: ".", fn: "Even", kind: "auto",
			before: ".next (s0 - 1) true", after: ".next (s0 - 1) false",
			probe: "implementation 1 2", want: ".done false", mutant: ".done true",
		}, {
			name: "lost third root on panic", dir: tripleFixture, pkg: ".", fn: "Fault", kind: "auto",
			before: "if x2 = x0 then (.panic", after: "if x2 ≠ x0 then (.panic",
			probe: "implementation 8 0 8 ⟨3⟩ ⟨7⟩ ⟨11⟩", want: ".panic (⟨4⟩,⟨7⟩,⟨4⟩)", mutant: ".panic (⟨4⟩,⟨7⟩,⟨11⟩)",
		}, {
			name: "lost panic state", dir: mutableFixture, pkg: ".", fn: "Advance", kind: "auto",
			before: "(.panic s1 x3)", after: "(.panic x2 x3)",
			probe: "implementation 1 0 ⟨7⟩ ⟨0⟩ 3 3", want: ".panic ⟨9⟩ ⟨0⟩", mutant: ".panic ⟨7⟩ ⟨0⟩",
		}, {
			name: "lost frame divisor", pkg: frameFixture, fn: "OuterTail", kind: "auto",
			before: ".next s0 s1 (1 : BitVec 16) s1 x2 true", after: ".next s0 s1 (1 : BitVec 16) s1 1 true",
			probe: "implementation 1 4 0 4", want: ".panic", mutant: ".done 5",
		}, {
			name: "short inner loop", dir: "../../testdata/conformance/m29_fuel", pkg: ".", fn: "Repeat", kind: "auto",
			before: ".next s0 s1 2 s1 true", after: ".next s0 s1 1 s1 true",
			probe: "implementation 1 9 4", want: ".exhausted", mutant: ".done 10",
		}, {
			name: "skipped loop helper", dir: "../../testdata/conformance/m24_composition", pkg: ".", fn: "Repeat", kind: "auto",
			before: "(Callee0.implementation s1)", after: "s1",
			probe: "implementation 2 9 3", want: ".done 11", mutant: ".done 9",
		}, {
			name: "lost append visibility", dir: aliasFixture, pkg: ".", fn: "Watch", kind: "auto",
			before: "(Storage.observe ", after: "((fun (root _dst _out : Window) => root) ",
			probe: "implementation (fun _ _ => 0) ⟨[7], [], 1, 0⟩",
			want:  "some ⟨[0, 7], [0], 0, 1⟩", mutant: "some ⟨[0, 0], [0], 0, 1⟩",
		}, {
			name: "unsigned wrapped comparison", dir: "testdata/guards", pkg: ".", fn: "Wrap", kind: "auto",
			before: "(Storage.signedLt storageLimit)", after: "Storage.lt",
			probe: "implementation (fun _ _ => 0) ⟨[42], [], 1, 0⟩",
			want:  "some ⟨[42], [], 1, 0⟩", mutant: "some ⟨[], [42], 1, 0⟩",
		}, {
			name: "reversed merge comparison", dir: storageFixture, pkg: ".", fn: "Pgids.Merge", kind: "auto",
			before: "(Storage.lt ", after: "(Storage.gt ",
			probe: "implementation (fun _ _ => 0) ⟨[1], [], 1, 0⟩ ⟨[2], [], 2, 0⟩",
			want:  "some ⟨[1, 2], [], 0, 0⟩", mutant: "some ⟨[2, 1], [], 0, 0⟩",
		}, {
			name: "inverted map identity", dir: mapsFixture, pkg: ".", fn: "Remove", kind: "auto",
			before: "if x0 = x1 then", after: "if x0 ≠ x1 then",
			probe: "implementation 1 1 ⟨false,0,true,3⟩ ⟨false,0,true,9⟩ true", want: "(0,false,⟨false,0,false,0⟩,⟨false,0,false,0⟩)", mutant: "(9,true,⟨false,0,false,0⟩,⟨false,0,true,9⟩)",
		}, {
			name: "stale interface receiver", dir: interfaceFrames, pkg: ".", fn: "Across", kind: "auto",
			before: "(x0 + 7)", after: "x0", probe: "implementation 7 true", want: "39", mutant: "32",
		}, {
			name: "wrong interface method", dir: dispatchFixture, pkg: ".", fn: "First", kind: "auto",
			before: "Callee0.implementation x0 0 1", after: "Callee1.implementation x0 0 1",
			probe: "implementation [2,1] true", want: ".done true", mutant: ".done false",
		},
		{
			name: "inverted pointer identity", dir: memoryFixture, pkg: ".", fn: "Same", kind: "auto",
			before: "if x0 = x1 then", after: "if x0 ≠ x1 then",
			probe: "implementation 1 1 ⟨4,5⟩ ⟨8,9⟩", want: "(true, ⟨4,5⟩, ⟨4,5⟩)", mutant: "(false, ⟨4,5⟩, ⟨8,9⟩)",
		},
		{
			name: "exclusive string upper bound", dir: stringFixture, pkg: ".", fn: "Window", kind: "auto",
			before: "x2 ≤ (x0.length : Int)", after: "x2 < (x0.length : Int)",
			probe: "implementation [7] 0 1", want: ".done [7]", mutant: ".panic",
		},
		{
			name: "inclusive byte slice upper bound",
			dir:  collectionFixture, pkg: ".", fn: "ByteAt", kind: "auto",
			before: "x1 < (x0.length : Int)", after: "x1 ≤ (x0.length : Int)",
			probe: "implementation [7] 1", want: ".panic", mutant: ".done 0",
		},
		{
			name: "omitted bounds check",
			pkg:  "./testdata/search", fn: "Ignored", kind: "lower-bound",
			before: " ∧ hi < xs.length", after: "",
			probe: "step [0] 0 0 1", want: ".invalid", mutant: ".next 0 0",
		},
		{
			name: "reversed branch",
			pkg:  "./testdata/bytecases", fn: "Branch", kind: "byte-loop",
			before: "if s1 < 10 then " + takeLeft + " else " + takeRight,
			after:  "if s1 < 10 then " + takeRight + " else " + takeLeft,
			probe:  "step 100 1 3", want: ".next 254 4", mutant: ".next 4 4",
		},
		{
			name: "changed callee argument",
			pkg:  "../../examples/search", fn: "LowerBoundHelper", kind: "lower-bound",
			before: "match Callee0.implementation lo hi with", after: "match Callee0.implementation lo lo with",
			probe: "step [0, 5, 9] 5 0 3", want: ".next 0 1", mutant: ".next 1 3",
		},
		{
			name: "swapped result tuple",
			pkg:  "math/bits", fn: "Add64", kind: "add64",
			before: "(" + sum + ", " + carry + ")", after: "(" + carry + ", " + sum + ")",
			probe: "implementation 1 2 0", want: "(3, 0)", mutant: "(0, 3)",
		},
		{
			name: "ignored writable lower bound",
			pkg:  "slices", fn: "reverseRangeOrdered", kind: "reverse-range",
			before: "(.next a (b - 1) xs)", after: "(.next 0 (b - 1) xs)",
			probe: "implementation [9,1,2,8] 1 3", want: "some [9,2,1,8]", mutant: "some [2,1,9,8]",
		},
		{
			name: "changed division guard",
			pkg:  "../../examples/scalars", fn: "Quot", kind: "scalar",
			before: "if x1 = 0 then", after: "if x1 = 1 then",
			probe: "implementation 7 0", want: ".divideByZero", mutant: ".number 0",
		},
		{
			name: "inverted local map equality", dir: localMapsFixture, pkg: ".", fn: "Words", kind: "auto",
			before: "if x1 = x0 then", after: "if x1 ≠ x0 then",
			probe: "implementation [255] [255] 5", want: "(6,true)", mutant: "(1,true)",
		}, {
			name: "wrong rune decoder", dir: stringOperationsFixture, pkg: ".", fn: "Find", kind: "auto",
			before: "Vergo.runeAt", after: "(fun (_ : List (BitVec 8)) (_ : Int) => (0 : Int))",
			probe: "implementation [255] 65533 2", want: ".done 0", mutant: ".done (-1)",
		}, {
			name: "lost error flag", dir: errorFixture, pkg: ".", fn: "Percent", kind: "auto",
			before: "then (0, (Callee0.implementation x))", after: "then (0, false)",
			probe: "implementation 101", want: "(0,true)", mutant: "(0,false)",
		}, {
			name: "lost loop error", dir: errorFixture, pkg: ".", fn: "Drain", kind: "auto",
			before: "(.done s0 true)", after: "(.done s0 false)",
			probe: "implementation 5 5 1", want: ".done 5 true", mutant: ".done 5 false",
		}, {
			name: "lost CutPrefix flag", pkg: "strings", fn: "CutPrefix", kind: "auto",
			before: "(.done (bound0.1, bound0.2))", after: "(.done (bound0.1, false))",
			probe: "implementation [97,98] [97]", want: ".done ([98],true)", mutant: ".done ([98],false)",
		}, {
			name: "lost CutSuffix flag", pkg: "strings", fn: "CutSuffix", kind: "auto",
			before: "(.done (bound0.1, bound0.2))", after: "(.done (bound0.1, false))",
			probe: "implementation [97,98] [98]", want: ".done ([97],true)", mutant: ".done ([97],false)",
		}, {
			name: "swapped string append", dir: stringOperationsFixture, pkg: ".", fn: "Copy", kind: "auto",
			before: "(x0 ++ x1)", after: "(x1 ++ x0)",
			probe: "implementation [255] [0]", want: "[255,0]", mutant: "[0,255]",
		},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := tc.dir
			if dir == "" {
				dir = "."
			}
			model, err := core.Render(core.ClearInputNames(evalLoad(t, dir, tc.pkg, tc.fn)), tc.kind)
			if err != nil {
				t.Fatal(err)
			}
			cut := strings.LastIndex(model, "-- Agreement certificate")
			if cut < 0 || strings.Count(model[:cut], tc.before) != 1 {
				t.Fatalf("expected one executable mutation site for %q", tc.before)
			}
			probe := func(result string) string {
				return "\nexample : " + tc.probe + " = " + result + " := by decide\n"
			}
			if _, out, err := check.Run(model + probe(tc.want) + audit); err != nil {
				t.Fatalf("original agreement or probe failed: %v\n%.1500s", err, out)
			}
			executable := strings.Replace(model[:cut], tc.before, tc.after, 1)
			if _, out, err := check.Run(executable + probe(tc.mutant) + typeAudit); err != nil {
				t.Fatalf("mutant failed to type-check or changed the wrong behavior: %v\n%.1500s", err, out)
			}
			if _, out, err := check.Run(executable + model[cut:] + audit); err == nil || !strings.Contains(out, "error: tactic 'rfl' failed") {
				t.Fatalf("expected Lean to reject agreement by reflexivity: %v\n%.1500s", err, out)
			}
		})
	}
}
