package core

import (
	"go/types"
	"testing"
)

func TestIntegerDomain(t *testing.T) {
	for _, arch := range []string{"386", "amd64"} {
		sizes := types.SizesFor("gc", arch)
		bits := int(sizes.Sizeof(types.Typ[types.Int]) * 8)
		for _, typ := range types.Typ {
			if typ.Info()&(types.IsInteger|types.IsUntyped) != types.IsInteger {
				continue
			}
			name := typ.Name()
			want := integerDomain{
				width:       int(8 * sizes.Sizeof(typ)),
				signed:      typ.Info()&types.IsUnsigned == 0,
				targetSized: name == "int" || name == "uint" || name == "uintptr",
			}
			if got := goInteger(name, bits); got != want {
				t.Errorf("%s/%s: got %+v, want %+v", arch, name, got, want)
			}
		}
	}
	for _, name := range []string{"byte", "rune", "bool", "int24", "uint128", "float32", ""} {
		if got := goInteger(name, 64); got != (integerDomain{}) {
			t.Errorf("noncanonical integer %q: %+v", name, got)
		}
	}
	for _, bits := range []int{0, 16, 128} {
		if goInteger("int", bits).width != 0 || goInteger("uint32", bits).width != 0 {
			t.Errorf("accepted invalid target width %d", bits)
		}
	}
}

func TestIntegerIRAdmission(t *testing.T) {
	allowedTypes := map[string]bool{
		"int": true, "int32": true, "int64": true,
		"uint": true, "uint8": true, "uint16": true, "uint32": true, "uint64": true,
		"int8": false, "int16": false, "uintptr": false,
		"int24": false, "rune": false, "byte": false,
	}
	for _, bits := range []int{32, 64} {
		for name, allowed := range allowedTypes {
			p := &Program{
				Version: 1, Bits: bits, Inputs: []string{name}, Results: []string{name},
				Entry: &Node{Kind: "return", Values: []*Expr{{Op: "arg", Type: name}}},
			}
			if err := Validate(p); (err == nil) != allowed {
				t.Errorf("%s on %d bits: allowed=%v, validation error=%v", name, bits, allowed, err)
			}
			if !allowed && (integerConversion(name, "int", bits) || integerConversion("int", name, bits)) {
				t.Errorf("accepted conversion involving unsupported %s on %d bits", name, bits)
			}
		}
	}
}
