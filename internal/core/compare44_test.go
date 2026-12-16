package core_test

import (
	"encoding/hex"
	"fmt"
	"strconv"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

func TestStdlibStringsCompare(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			t.Run("assembly_boundary", func(t *testing.T) {
				p, err := core.Load(".", "strings", "Compare")
				if p != nil || err == nil ||
					!strings.HasPrefix(err.Error(), "compare.go:") ||
					!strings.Contains(err.Error(), "unsupported callee: internal/bytealg.CompareString(a, b): compare_native.go:") ||
					!strings.HasSuffix(err.Error(), "unsupported callee: abigen_runtime_cmpstring(a, b): internal/bytealg.abigen_runtime_cmpstring: missing SSA body") {
					t.Fatalf("expected rejection at bytealg assembly boundary, got %v, %v", p, err)
				}
			})
			t.Run("cmp_reference", func(t *testing.T) {
				checkCompareReference(t, bits)
			})
		})
	}
}

func checkCompareReference(t *testing.T, bits int) {
	t.Helper()
	// Only cmp.Compare[string] has IR. Use the native target as the oracle.
	raw := runNativeFixture(t, "testdata/compare44", "TestNative")
	p := evalLoad(t, ".", "cmp", "Compare[string]")
	if p.Bits != bits {
		t.Fatalf("got %d bits, want %d", p.Bits, bits)
	}
	q, model := replayModel(t, p)
	var probes strings.Builder
	count := 0
	for line := range strings.SplitSeq(string(raw), "\n") {
		row, ok := strings.CutPrefix(line, fmt.Sprintf("compare/%d ", bits))
		if !ok {
			continue
		}
		left, rest, _ := strings.Cut(row, "/")
		right, result, _ := strings.Cut(rest, "/")
		a, errA := hex.DecodeString(left)
		b, errB := hex.DecodeString(right)
		want, err := strconv.Atoi(result)
		if errA != nil || errB != nil || err != nil || want < -1 || want > 1 {
			t.Fatalf("bad native observation %q", line)
		}
		args := []core.Value{stringValue(string(a)), stringValue(string(b))}
		for _, program := range []*core.Program{p, q} {
			checkEval(t, program, args, nil, uint64(want))
		}
		oracleExample(&probes, leanNatList(args[0].Slice)+" "+leanNatList(args[1].Slice), fmt.Sprintf("(%d)", want))
		count++
	}
	if count != 10 {
		t.Fatalf("got %d observations, want 10", count)
	}
	checkOracleLean(t, model, probes.String())
}
