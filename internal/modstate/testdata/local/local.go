package local

import "github.com/nickethier/vergo/pkg/contract"

func Scan(xs []uint64) {
	for i, v := range xs {
		if contract.Spec {
			var c contract.C
			c.Invariant(0 <= i && i < len(xs))
			c.Assert(i < len(xs))
		}
		if v == 0 {
			continue
		}
		_ = v
	}
}

func Positive(v uint64) uint64 { return v }

func ScanCalls(xs []uint64) {
	for i, v := range xs {
		if contract.Spec {
			var c contract.C
			c.Invariant(0 <= i && i <= len(xs))
			c.Assert(i < len(xs))
		}
		if v == 0 {
			continue
		}
		_ = Positive(v)
	}
}

// Without the continue, the first zero violates Positive's requirement.
func MissingGuard(xs []uint64) {
	for i, v := range xs {
		if contract.Spec {
			var c contract.C
			c.Invariant(0 <= i)
			c.Assert(i < len(xs))
		}
		_ = Positive(v)
	}
}
