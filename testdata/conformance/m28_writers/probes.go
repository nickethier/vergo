package writers

type Account struct{ Balance uint64 }

func move(from, to *Account, amount uint64) {
	from.Balance -= amount
	to.Balance += amount
}

func Transfer(from, to *Account, amount uint64) uint64 {
	move(from, to, amount)
	return to.Balance
}
