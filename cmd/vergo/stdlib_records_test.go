//go:build stdlib

package main

import (
	"bytes"
	"encoding/json"
	"os/exec"
	"path/filepath"
	"testing"
)

func TestStdlibRecordProofs(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	t.Setenv("GOOS", "linux")

	examples := []struct {
		name, pkg, dir, selector, roots string
	}{
		{"Point", "image", "geometry", "-machine", "Point.Add,Point.Sub,Point.Mul"},
		{"Rectangle", "image", "geometry", "-machine", "Rectangle.Canon,Rectangle.Intersect,Rectangle.Union"},
		{"Uint128", "net/netip", "netip", "-machine", "uint128.and,uint128.or,uint128.xor,uint128.addOne,uint128.not,uint128.subOne"},
		{"Masks", "net/netip", "netip", "-func", "mask6"},
		{"MasksClear", "net/netip", "netip", "-func", "uint128.bitsClearedFrom"},
		{"MasksSet", "net/netip", "netip", "-func", "uint128.bitsSetFrom"},
		{"Addr", "net/netip", "netip", "-machine", "Addr.Next,Addr.Prev"},
		{"Contains", "net/netip", "netip", "-func", "Prefix.Contains"},
		{"Overlaps", "net/netip", "netip", "-func", "Prefix.Overlaps"},
	}
	for _, target := range []struct {
		arch string
		bits int
	}{{"386", 32}, {"amd64", 64}} {
		t.Run(target.arch, func(t *testing.T) {
			t.Setenv("GOARCH", target.arch)
			for _, example := range examples {
				t.Run(example.name, func(t *testing.T) {
					dir := filepath.Join("..", "..", "examples", example.dir)
					args := []string{"check", "-profile", "auto", "-pkg", example.pkg, example.selector, example.roots,
						"-contract", filepath.Join(dir, example.name+".lean"),
						"-proof", filepath.Join(dir, example.name+"Proof.lean")}
					var output bytes.Buffer
					runErr := run(args, &output)
					var got struct {
						report
						Assumptions map[string]string `json:"model_assumptions"`
						Package     string
						Bits        int `json:"int_bits"`
					}
					if err := json.Unmarshal(output.Bytes(), &got); err != nil {
						t.Fatalf("decode check report: %v (check: %v)", err, runErr)
					}
					zone := example.name == "Addr" || example.name == "Contains" || example.name == "Overlaps"
					if (got.Assumptions["netip.zone"] != "") != zone || (got.Assumptions["error.nonNil"] != "") != (example.name == "Overlaps") {
						t.Errorf("unexpected model assumptions %v", got.Assumptions)
					}
					if runErr != nil || got.Status != "model_proved" || got.Package != example.pkg ||
						got.Bits != target.bits || got.Translation != "ir_model_agreement" ||
						len(got.Certificate) != 64 || got.Diagnostics == "" {
						t.Fatalf("check: %v, status=%q package=%q bits=%d translation=%q certificate=%q\n%.1500s",
							runErr, got.Status, got.Package, got.Bits, got.Translation, got.Certificate, got.Diagnostics)
					}
				})
			}
		})
	}
}
