package core_test

import (
	"math"
	"math/rand/v2"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

func TestFloatBitsBesideArithmetic(t *testing.T) {
	t.Setenv("GOWORK", "off")
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "mips64le") // Modf has no assembly here
	const fixture = "testdata/floatbits"
	for _, name := range []string{"Input", "Magnitude", "TakeSign", "TakeSign32", "Fraction"} {
		if _, err := core.Load(fixture, ".", name); err != nil {
			t.Errorf("%s: %v", name, err)
		}
	}
	for _, name := range []string{"Sum", "Call", "Result", "SignOfSum", "Wide", "Joined", "Either", "Loop", "Sorted"} {
		if _, err := core.Load(fixture, ".", name); err == nil || !strings.Contains(err.Error(), "bits of a floating-point number beside arithmetic") {
			t.Errorf("%s: %v", name, err)
		}
	}
}

// On most processors Go rounds to whole numbers in assembly, which the proofs in
// stdlib/math do not cover. This compares it, as compiled for the host, with the
// models of the Go code that they are about.
func TestWholeNumbersMatchAssembly(t *testing.T) {
	t.Setenv("GOWORK", "off")
	t.Setenv("GOOS", "linux")
	inputs := []float64{0, 0.5, 1, 1.5, 2, 2.5, 1<<31 - 0.5, 1 << 31, 1 << 32, 1<<51 + 0.5, 1<<52 - 0.5, 1<<52 + 1, 1 << 53, 1 << 63,
		math.SmallestNonzeroFloat64, 0x1p-1022, 0x1p-1022 - 0x1p-1074, 1 - 0x1p-53, 1 + 0x1p-52, math.MaxFloat64, math.Inf(1), math.NaN()}
	random := rand.New(rand.NewPCG(1, 2))
	for range 2000 {
		inputs = append(inputs, math.Float64frombits(random.Uint64()), math.Ldexp(random.Float64(), random.IntN(56)))
	}
	for name, native := range map[string]func(float64) float64{"Floor": math.Floor, "Ceil": math.Ceil, "Trunc": math.Trunc} {
		for _, arch := range []string{"mips64le", "arm"} {
			t.Run(name+"/"+arch, func(t *testing.T) {
				t.Setenv("GOARCH", arch)
				p := evalLoad(t, ".", "math", name)
				for _, input := range inputs {
					for _, x := range []float64{input, -input} {
						out, err := core.Eval(p, []core.Value{{Word: math.Float64bits(x)}})
						if err != nil {
							t.Fatal(err)
						}
						got, want := math.Float64frombits(out[0].Word), native(x)
						if math.Float64bits(got) != math.Float64bits(want) && !(math.IsNaN(got) && math.IsNaN(want)) {
							t.Errorf("%s(%v) is %v in Go's Go code and %v in assembly", name, x, got, want)
						}
					}
				}
			})
		}
	}
}
