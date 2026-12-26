//go:build stdlib

package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// Load the actual standard library methods selected by the Go toolchain.
// The contracts use byte concatenation. A single proof works for both
// orders and all three widths, including every truncated input.
func TestStdlibBinaryProofs(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	t.Setenv("GOOS", "linux")
	dir := filepath.Join("..", "..", "stdlib", "encoding", "binary")
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			for _, order := range []string{"Little", "Big"} {
				for _, width := range []int{16, 32, 64} {
					name := fmt.Sprintf("%s%d", order, width)
					method := fmt.Sprintf("%sEndian.Uint%d", strings.ToLower(order), width)
					t.Run(method, func(t *testing.T) {
						var buf bytes.Buffer
						err := run([]string{"check", "-profile", "auto", "-pkg", "encoding/binary", "-func", method,
							"-contract", filepath.Join(dir, name+".lean"), "-proof", filepath.Join(dir, "Proof.lean")}, &buf)
						var got struct {
							report
							Bits        int                `json:"int_bits"`
							Interfaces  renderedInterfaces `json:"render_interfaces"`
							Assumptions map[string]string  `json:"model_assumptions"`
						}
						if err != nil || json.Unmarshal(buf.Bytes(), &got) != nil || got.Bits != bits ||
							got.Status != "model_proved" || got.Translation != "ir_model_agreement" ||
							len(got.Certificate) != 64 || got.Assumptions["slice_read"] == "" || len(got.Interfaces.Functions) != 1 {
							t.Fatalf("check %s: %v\n%.1600s", method, err, buf.String())
						}
						abi := got.Interfaces.Functions[0]
						if !abi.MayPanic || abi.Writable || len(abi.Binders) != 2 ||
							abi.Binders[1].Value.GoType != "[]uint8" || len(abi.Results) != 1 || abi.Results[0].Width != width {
							t.Fatalf("unexpected boundary: %+v", abi)
						}
					})
				}
			}
		})
	}
}
