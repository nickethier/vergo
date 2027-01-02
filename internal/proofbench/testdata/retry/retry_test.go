package retry

import (
	"encoding/binary"
	"testing"
)

func RuleCollector(a, b uint8) bool      { return (Collect(a, b) == 1) == (a == b) }
func RuleCollectorFalse(a, b uint8) bool { return Collect(a, b) == 2 }
func RuleEncodedSize(x uint16) bool      { n := Size(x); return n >= 1 && n <= 3 }
func RuleEncodedSizeFalse(x uint16) bool { return Size(x) < 3 }
func RuleHost(s string) bool             { return !Local(s) || len(s) >= 3 }
func RuleHostFalse(s string) bool        { return Local(s) }

func TestWorkloads(t *testing.T) {
	for n := range 1 << 16 {
		a, b := uint8(n>>8), uint8(n)
		if !RuleCollector(a, b) {
			t.Fatalf("collector disagrees for %d, %d", a, b)
		}
		var buf [binary.MaxVarintLen16]byte
		if Size(uint16(n)) != binary.PutUvarint(buf[:], uint64(n)) || !RuleEncodedSize(uint16(n)) {
			t.Fatalf("encoded size disagrees for %d", n)
		}
	}
	for _, host := range []string{"", "localhost", "::1", "127.0.0.1", "localhost.", "\xff"} {
		if !RuleHost(host) {
			t.Fatalf("unexpected local host %q", host)
		}
	}
	if RuleCollectorFalse(1, 1) || RuleEncodedSizeFalse(16384) || RuleHostFalse("") {
		t.Fatal("lost a false control")
	}
}
