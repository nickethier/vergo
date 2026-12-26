package shop

// ShareBill splits a bill as evenly as it can. The first people pay the cents
// that are left over.
func ShareBill(cents, people int) []int {
	shares := make([]int, people)
	for i := range shares {
		shares[i] = cents / people
		if i < cents%people {
			shares[i]++
		}
	}
	return shares
}

// LimitDiscounts keeps each discount between 0 and 100 percent.
func LimitDiscounts(percents []int) []int {
	out := make([]int, len(percents))
	for i, p := range percents {
		out[i] = p
		if out[i] < 0 {
			out[i] = 0
		}
		if out[i] > 100 {
			out[i] = 100
		}
	}
	return out
}

// StampsFor gives a stamp for each 10 euros, and five at most.
func StampsFor(euros int) int {
	stamps := 0
	for i := 1; i <= 5; i++ {
		if euros >= i*10 {
			stamps++
		}
	}
	return stamps
}
