package safety

import "github.com/nickethier/vergo/pkg/contract"

func Guarded(x, y uint8) bool    { return y != 0 && x/y > 0 }
func Reversed(x, y uint8) bool   { return x/y > 0 && y != 0 }
func Remainder(x, y uint8) uint8 { return x % y }
func Identity(x uint8) uint8     { return x }
func Argument(x, y uint8) uint8  { return Identity(x / y) }
func Ordered(x, y uint8) uint8   { return 1/x + 1%y }
func Wrapped(x uint8) uint8      { return 1 / (x + 1) }
func Reviewed(x, y uint64) (r uint64) {
	if contract.Spec {
		var c contract.C
		c.Requires(y != 0)
	}
	return x / y
}
