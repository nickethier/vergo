package core_test

import (
	"math/rand/v2"
	"reflect"
	"strings"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/core/testdata/durations"
)

// durationTexts are near the edges of time.ParseDuration.
var durationTexts = []string{
	"", "0", "-0", "+0", "+", "-", "00", "5", "s", ".s", "-.s", ".5s", "5.s", "1h30m", "-1h30m", "+1.5h", "1h 30m",
	"1.2.3s", "3us", "3\u00b5s", "3\u03bcs", "3\u00b5", "1d", "1hh", "1H", "1\xffs", "1\u20acs", "1\"s", "1\x00s", "1\ufffds", "1ns1ns",
	"9223372036854775807ns", "9223372036854775808ns", "-9223372036854775808ns", "-9223372036854775809ns", "18446744073709551616ns",
	"2562047h47m16.854775807s", "2562047h47m16.854775808s", "-2562047h47m16.854775808s", "2562048h",
	"0.3333333333333333333h", "0.100000000000000000000h", "0.830103483285477580700h", "0.9999999999999999999999ns", "922337203685477580h",
}

func durationSamples(typ reflect.Type) any {
	switch typ {
	case reflect.TypeFor[string]():
		return durationTexts
	case reflect.TypeFor[time.Duration]():
		return []time.Duration{7}
	}
	return []int64{0, 1}
}

// Compare compiled Go, the evaluator and Lean for time.ParseDuration.
func TestDurations(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	compareFunctions(t, "./testdata/durations", map[string]any{
		"Parse": durations.Parse, "Wait": durations.Wait, "Fixed": durations.Fixed,
	}, durationSamples)
}

// The evaluator runs the same model as Lean, but fast enough for many texts.
func TestDurationsAgainstGo(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	random := rand.New(rand.NewPCG(10, 8))
	pieces := []string{
		"0", "1", "9", "59", "4611686018427387904", "9223372036854775807", ".", "-", "+", "h", "m", "s", "ms", "us", "ns", "\u00b5s", "\u03bcs",
		"d", " ", "\"", "\xff", "\xc2", "\ufffd", "\u20ac",
	}
	units := []string{"h", "m", "s", "ms", "us", "\u00b5s", "\u03bcs", "ns"}
	digits := func(n int) string {
		var b strings.Builder
		for range n {
			b.WriteByte(byte('0' + random.IntN(10)))
		}
		return b.String()
	}
	texts := append([]string{}, durationTexts...)
	for range 200 {
		var b strings.Builder
		for range random.IntN(7) {
			b.WriteString(pieces[random.IntN(len(pieces))])
		}
		texts = append(texts, b.String())
	}
	for range 400 { // most of these are durations
		var b strings.Builder
		b.WriteString([]string{"", "-", "+"}[random.IntN(3)])
		for range 1 + random.IntN(3) {
			b.WriteString(digits(1 + random.IntN(5)))
			if random.IntN(2) == 0 {
				b.WriteString("." + digits(random.IntN(24)))
			}
			b.WriteString(units[random.IntN(len(units))])
		}
		texts = append(texts, b.String())
	}
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			p := evalLoad(t, "./testdata/durations", ".", "Parse")
			for _, s := range texts {
				in, _ := encodeValue(reflect.ValueOf(s))
				d, ok := durations.Parse(s)
				number, _ := encodeValue(reflect.ValueOf(d))
				valid, _ := encodeValue(reflect.ValueOf(ok))
				got, err := core.EvalFuel(p, []core.Value{in}, 10000)
				if err != nil || !sameValues(got, []core.Value{number, valid}) {
					t.Fatalf("%q: got %v, %v, want %v, %v", s, got, err, d, ok)
				}
			}
		})
	}
}
