package main

import (
	"bytes"
	"encoding/json"
	"os/exec"
	"strings"
	"testing"
)

// A theorem for only one witness, or conditional on a successful result,
// is still useful. Neither gives the checker permission to claim coverage.
func TestModelClaimScope(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean unavailable")
	}
	root := authorTestModule(t)
	t.Chdir(root)
	writeAuthorTestFile(t, root, "p.go", `package p
func First() bool {
 m:=map[bool]uint8{false:0,true:1}
 for k:=range m{return k}
 return false
}
func Wrap(s []uint64) []uint64 {
 if int(^uint(0)>>1)+len(s)<len(s){return s}
 return s[:0]
}
`)
	for _, tc := range []struct{ name, contract, proof string }{
		{"First", "implementation false = false", "rfl"},
		{"Wrap", "∀ grow x w, implementation grow x = some w → implementation grow x ≠ none", "intro grow x w h; rw [h]; simp"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			writeAuthorTestFile(t, root, "Goal.lean", "import Model\ndef Contract : Prop := "+tc.contract+"\n")
			writeAuthorTestFile(t, root, "GoalProof.lean", "import Contract\ntheorem proved : Contract := by\n  "+tc.proof+"\n")
			var buf bytes.Buffer
			if err := run([]string{"check", "-profile", "auto", "-func", tc.name, "-contract", "Goal.lean", "-proof", "GoalProof.lean"}, &buf); err != nil {
				t.Fatalf("%v %s", err, buf.String())
			}
			var r engineResult
			if err := json.Unmarshal(buf.Bytes(), &r); err != nil || r.Status != "model_proved" || r.ClaimScope != "model" || !r.validRendering(0) {
				t.Fatalf("invalid report %v %s", err, buf.String())
			}
			abi := r.Interfaces.Functions[0]
			if tc.name == "First" && !abi.MapOrder {
				t.Fatal("missing order witness")
			}
			if tc.name == "Wrap" {
				summary := verificationSummary(verificationReport{Checks: []verificationCheck{{Property: r.Status, Report: buf.Bytes()}}}, false)
				if !strings.Contains(summary, "partial model") || !strings.Contains(strings.Join(authorDomain(abi, ""), " "), "grow policies") {
					t.Fatal(summary)
				}
				r.Interfaces.Functions[0].Guards = nil
				if r.validRendering(0) {
					t.Fatal("lost guards accepted")
				}
				r.Interfaces.Functions[0] = abi
			}
			r.ClaimScope = "go"
			if r.validRendering(0) {
				t.Fatal("accepted unsupported promotion")
			}
		})
	}
}
