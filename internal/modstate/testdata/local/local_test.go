package local

import "github.com/nickethier/vergo/contract"

func ContractValue(c contract.C, input, result uint64) {
	c.For(Positive)
	c.Requires(input != 0)
}
