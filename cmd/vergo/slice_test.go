//go:build stdlib

package main

import (
	"bytes"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/testutil"
)

func TestSliceEvidence(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	for _, tc := range []struct{ action, profile, pkg, name, arch, helper string }{
		{"check", "slice-index", "slices", "Index", "386", ""},
		{"check", "slice-index", "slices", "Index", "amd64", ""},
		{"validate", "slice-index", "slices", "Index", "amd64", ""},
		{"validate", "scan", "slices", "Contains", "386", "Index"},
		{"validate", "lower-bound", "../../examples/search", "LowerBound", "amd64", ""},
		{"validate", "lower-bound", "../../examples/search", "LowerBoundHelper", "amd64", "Midpoint"},
	} {
		t.Run(tc.action+tc.name+tc.arch, func(t *testing.T) {
			t.Setenv("GOOS", "linux")
			t.Setenv("GOARCH", tc.arch)
			args := []string{tc.action, "-profile", tc.profile, "-pkg", tc.pkg, "-func", tc.name}
			want := "translation_validated"
			if tc.action == "check" {
				args = append(args, "-proof", "../../examples/slices/Index.proof")
				want = "model_proved"
			}
			var b bytes.Buffer
			err := run(args, &b)
			var r struct {
				Status, Translation, Diagnostics, Helper string
				HelperCert                               string `json:"helper_certificate_sha256"`
				HelperIR                                 string `json:"helper_ir_sha256"`
				HelperModel                              string `json:"helper_model_sha256"`
				Cert                                     string `json:"certificate_sha256"`
				Bits                                     int    `json:"int_bits"`
			}
			bits := 64
			if tc.arch == "386" {
				bits = 32
			}
			if json.Unmarshal(b.Bytes(), &r) != nil || err != nil || r.Status != want || r.Bits != bits || len(r.Cert) != 64 || r.Translation != "slice_ir_model_agreement" {
				t.Fatalf("%v %+v", err, r)
			}
			if r.Helper != tc.helper || tc.helper != "" && (len(r.HelperCert) != 64 || len(r.HelperIR) != 64 || len(r.HelperModel) != 64) {
				t.Fatalf("expected agreement evidence for %q, got %+v", tc.helper, r)
			}
		})
	}
}

// Keep the proof files fixed across changes in both caller and callee.
func TestScanComposition(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	dir := t.TempDir()
	write := func(name, body string) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(dir, name), []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	write("go.mod", testutil.GoMod("scans"))
	const base = `package scans
 func Find(xs []uint64,k uint64)int{for n:=range xs{if xs[n]==k{return n}};return -1}
 func Counted(xs []uint64,k uint64)int{for i:=0;i<len(xs);i++{if k==xs[i]{return i}};return -1}
 func Member(xs []uint64,k uint64)bool{return Find(xs,k)>=0}
 func EqualSelf(x,y []uint64)bool{if len(x)!=len(y){return false};for i:=range x{if x[i]!=x[i]{return false}};return true}
 func Zero(x []uint64)uint64{if len(x)<1{panic("empty")};m:=uint64(0);for i:=1;i<len(x);i++{m=min(m,x[i])};return m}
 `
	write("scans.go", base)
	proofs, e := filepath.Abs("../../examples/slices")
	if e != nil {
		t.Fatal(e)
	}
	t.Chdir(dir)
	t.Setenv("GOWORK", "off")
	args := func(fn, kind, proof string) []string {
		return []string{"-profile", "scan", "-func", fn, "-spec", kind, "-proof", filepath.Join(proofs, proof+".proof")}
	}
	replayCheck(t, "model_proved", args("Counted", "index", "Index")...)
	for _, a := range [][]string{args("EqualSelf", "equal", "Equal"), args("Zero", "min", "Min")} {
		r := replayCheck(t, "unknown", a...)
		if !strings.Contains(r.Diagnostics, "error:") {
			t.Fatal("expected failed algorithm proof", r)
		}
	}
	caller := args("Member", "contains", "Contains")
	replayCheck(t, "unknown", caller...)
	caller = append(caller, "-helper-proof", filepath.Join(proofs, "Index.proof"))
	ok := replayCheck(t, "model_proved", caller...)
	if ok.Helper != "Find" || len(ok.HelperProof) != 64 {
		t.Fatal("missing dependency", ok)
	}
	for _, m := range [][2]string{{">=0", ">0"}, {"xs[n]==k", "xs[n]!=k"}, {"return -1", "return 0"}, {"return n", "return n+1"}, {"xs[n]", "xs[0]"}} {
		write("scans.go", strings.Replace(base, m[0], m[1], 1))
		bad := replayCheck(t, "unknown", caller...)
		if ok.Build.Digest == bad.Build.Digest || ok.IR == bad.IR || !strings.Contains(bad.Diagnostics, "error:") {
			t.Fatal("expected rejected edit", m, bad)
		}
	}
}

func TestScanContracts(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	t.Setenv("GOOS", "linux")
	for _, arch := range []string{"amd64", "386"} {
		t.Setenv("GOARCH", arch)
		for _, name := range []string{"Equal", "Contains", "Min", "Max"} {
			t.Run(name+arch, func(t *testing.T) {
				args := []string{"-profile", "scan", "-pkg", "slices", "-func", name, "-spec", strings.ToLower(name), "-proof", "../../examples/slices/" + name + ".proof"}
				if name == "Contains" {
					args = append(args, "-helper-proof", "../../examples/slices/Index.proof")
				}
				r := replayCheck(t, "model_proved", args...)
				if r.Translation != "slice_ir_model_agreement" || len(r.Certificate) != 64 {
					t.Fatal("incomplete certificate", r)
				}
			})
		}
	}
}
