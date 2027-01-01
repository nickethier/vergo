package gaps

import "github.com/nickethier/vergo/pkg/contract"

func F(x uint8) (r uint8) {
	if contract.Spec {
		var c contract.C
		c.Ensures(r == x)
	}
	return x
}

func Unknown(f func(uint8) uint8, x uint8) uint8 { return f(x) }
