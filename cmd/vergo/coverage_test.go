package main

import (
	"bytes"
	"encoding/json"
	"os/exec"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

func TestReturnCoverage(t *testing.T) {
	root := authorTestModule(t)
	t.Chdir(root)
	writeAuthorTestFile(t, root, "p.go", `package p
import "slices"
func Array(a [4]byte) [4]byte { return a }
func nonzero(x byte) bool { return x != 0 }
func Named(xs []byte) int { return slices.IndexFunc(xs, nonzero) }
func First() bool {
 m:=map[bool]uint8{false:0,true:1}
 for k:=range m{return k}
 return false
}
func Sum(a,b uint8) uint8 {
 m:=map[bool]uint8{false:a,true:b}
 var s uint8
 for _,v:=range m{s+=v}
 return s
}
func Sum3(a,b,c uint8) uint8 {
 m:=map[uint8]uint8{1:a,2:b,3:c}
 var s uint8
 for _,v:=range m{s+=v}
 return s
}
func Twice() bool {
 m:=map[uint8]uint8{1:0,2:0,3:0}
 var a,b uint8
 for k:=range m{a=k;break}
 for k:=range m{b=k;break}
 return a==b
}
func Grow(x []uint64) []uint64 {
 y:=make([]uint64,len(x))
 copy(y,x)
 return append(y,x...)
}
`)
	const search = `def Domain (xs : List (BitVec 8)) : Prop := xs = []
def Post (_ : List (BitVec 8)) (r : Int) : Prop := r = -1
def Budget (_ : List (BitVec 8)) : Nat := `
	const growth = `def Domain (x : Window) : Prop := x = ⟨[1],[],0,0⟩
def Post (_ r : Window) : Prop := `
	for _, tc := range []struct {
		name, fn, contract, proof string
		reject                    bool
	}{
		{"both orders", "Sum", `def Domain (_ _ : Nat) : Prop := True
def Post (a b r : Nat) : Prop := r = (a+b)%256`, `
  refine ⟨⟨0,0,by simp [Domain]⟩, ?_⟩
  intro a b _ order
  cases order <;> simp [Post, implementation] <;> omega`, false},
		{"every order of three keys", "Sum3", `def Domain (_ _ _ : Nat) : Prop := True
def Post (a b c r : Nat) : Prop := r = (a+b+c)%256`, `
  refine ⟨⟨0,0,0,by simp [Domain]⟩, ?_⟩
  intro a b c _ order
  unfold Post implementation
  repeat' split
  all_goals omega`, false},
		{"sufficient fuel", "Named", search + "1", `
  refine ⟨⟨[],by simp [Domain]⟩, ?_⟩
  rintro xs ⟨_,h⟩
  change xs = [] at h
  subst xs
  exact ⟨-1,rfl,rfl⟩`, false},
		{"all growth policies", "Grow", growth + "r.data = [1,1]", `
  refine ⟨⟨⟨[1],[],0,0⟩,by simp [Domain,Storage.cap]⟩, ?_⟩
  rintro x ⟨_,h⟩ grow
  change x = _ at h
  subst x
  exact ⟨_,rfl,rfl⟩`, false},
		// Prove the negation, then insist the independent Audit rejects promotion.
		{"impossible domain", "Sum", `def Domain (a _ : Nat) : Prop := a = 256
def Post (_ _ _ : Nat) : Prop := True`, `
  rintro ⟨⟨a,b,⟨_,ha⟩,_,h⟩,_⟩
  unfold Domain at h
  omega`, true},
		{"impossible array length", "Array", `def Domain (a : Vector (BitVec 8) 4) : Prop := a.toList.length = 0
def Post (_ _ : Vector (BitVec 8) 4) : Prop := True`, `
  rintro ⟨⟨a,⟨h,_⟩,ha⟩,_⟩
  unfold Domain at ha
  omega`, true},
		{"noncanonical window", "Grow", `def Domain (x : Window) : Prop := x.offset = 1
def Post (_ _ : Window) : Prop := True`, `
  rintro ⟨⟨x,⟨_,_,_,_,hoff⟩,h⟩,_⟩
  unfold Domain at h
  omega`, true},
		{"fixed order", "First", `def implementation (_ : Bool) := false
def Domain : Prop := True
def Post (r : Bool) : Prop := r = false`, `
  intro h
  have bad : true = false := h.2 h.1 true
  contradiction`, true},
		{"reused traversal choice", "Twice", `def Domain : Prop := True
def Post (r : Bool) : Prop := r = true`, `
  intro h
  have bad : implementation 0 5 = true := h.2 trivial 0 5
  contradiction`, true},
		{"fixed growth", "Grow", growth + "r.spare = []", `
  intro h
  obtain ⟨r,eq,post⟩ := h.2 ⟨[1],[],0,0⟩ (by simp [Domain, Storage.cap]) (fun _ _ => 1)
  have e : some (⟨[1,1],[0],0,0⟩ : Window) = some r := eq
  rw [← Option.some.inj e] at post
  exact List.cons_ne_nil _ _ post`, true},
		{"insufficient fuel", "Named", search + "0", `
  intro h
  obtain ⟨r,eq,_⟩ := h.2 [] (by simp [Domain])
  have bad : Step.exhausted = Step.done r := eq
  contradiction`, true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			writeAuthorTestFile(t, root, "Goal.lean", "import Model\n"+tc.contract+"\n")
			goal := "Contract"
			if tc.reject {
				goal = "¬ Contract"
			}
			writeAuthorTestFile(t, root, "GoalProof.lean", "import Contract\ntheorem proved : "+goal+" := by\n"+tc.proof+"\n")
			args := []string{"obligations", "-coverage", "-profile", "auto", "-func", tc.fn, "-contract", "Goal.lean"}
			var buf bytes.Buffer
			if err := run(args, &buf); err != nil {
				t.Fatal(err)
			}
			var report struct {
				Status      string
				ModuleSHA   map[string]string `json:"module_sha256"`
				Scope       string            `json:"claim_scope"`
				Goal        coverageGoal      `json:"return_coverage"`
				Modules     map[string]string `json:"modules"`
				Diagnostics string
			}
			if err := json.Unmarshal(buf.Bytes(), &report); err != nil || report.Scope != "model" ||
				report.Status != "obligations_generated" || report.Goal.Function != tc.fn ||
				report.Goal.Proposition == "" || report.Goal.Application == "" ||
				report.Goal.ModelSHA256 != digest([]byte(report.Modules["Model"])) ||
				!strings.Contains(report.Modules["Audit"], "_root_.And") ||
				!strings.Contains(report.Modules["Coverage"], report.Goal.Proposition) ||
				!strings.Contains(report.Modules["Contract"], report.Goal.Application) ||
				!strings.Contains(report.Modules["Audit"], report.Goal.Application) {
				t.Fatalf("bad generated coverage: %v %+v", err, report.Goal)
			}
			if _, err := exec.LookPath("lean"); err != nil {
				return
			}
			audit := digest([]byte(report.Modules["Audit"]))
			report.ModuleSHA = nil
			args[0] = "check"
			buf.Reset()
			err := run(append(args, "-proof", "GoalProof.lean"), &buf)
			if e := json.Unmarshal(buf.Bytes(), &report); e != nil {
				t.Fatal(e)
			}
			if report.ModuleSHA["Audit"] != audit {
				t.Fatalf("checked a different audit: %v", err)
			}
			if tc.reject {
				if err == nil || !strings.Contains(err.Error(), "Lean module Audit failed") || report.Scope != "model" {
					t.Fatalf("expected audit rejection, got %v %s", err, report.Diagnostics)
				}
			} else if err != nil || report.Status != "model_proved" || report.Scope != "model_return_coverage" {
				t.Fatalf("expected coverage, got %v %s", err, report.Diagnostics)
			}
		})
	}
}

func TestCoverageRejectsUnknownInterfaces(t *testing.T) {
	for _, abi := range []core.RenderInterface{
		{Adapter: "panic-outcome"}, {Adapter: "fuel-step"}, {Adapter: "storage"},
		{Adapter: "direct", MapOrder: true}, {Adapter: "direct", MayExhaust: true},
		{Adapter: "direct", Binders: []core.RenderBinder{{Padding: true}}},
		{Adapter: "direct", Binders: []core.RenderBinder{{Value: core.RenderValue{LeanType: "Mystery"}}}},
	} {
		if _, err := returnCoverage(abi, ""); err == nil {
			t.Fatalf("accepted %+v", abi)
		}
	}
}
