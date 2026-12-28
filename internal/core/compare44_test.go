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
			// The result of the assembly is a named assumption.
			t.Run("documented_result", func(t *testing.T) {
				p := evalLoad(t, ".", "strings", "Compare")
				if text := fmt.Sprint(core.ModelAssumptions([]*core.Program{p})); !strings.Contains(text, "compares two strings with strings.Compare. Vergo did not translate its code") {
					t.Errorf("assumptions %s", text)
				}
				checkCompareReference(t, p, bits)
			})
			t.Run("cmp_reference", func(t *testing.T) {
				checkCompareReference(t, evalLoad(t, ".", "cmp", "Compare[string]"), bits)
			})
		})
	}
}

func checkCompareReference(t *testing.T, p *core.Program, bits int) {
	t.Helper()
	// Use the native target as the oracle.
	raw := runNativeFixture(t, "testdata/compare44", "TestNative")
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
