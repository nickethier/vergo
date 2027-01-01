package quota

import "github.com/nickethier/vergo/internal/modcontract/testdata/contract"

func ContractRemaining(c contract.C, limit, used, result uint64) {
	c.Requires(used <= limit)
	c.Ensures(result == limit-used)
}

func ContractBalance(c contract.C, limit, used, result uint64) {
	c.For(Left)
	c.Requires(used <= limit)
	c.Ensures(result == limit-used)
}
