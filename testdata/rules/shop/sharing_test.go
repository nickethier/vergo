package shop

func RuleShareBillFair(cents, people, i, j int) bool {
	if cents < 0 || people < 1 || i < 0 || j < i || j >= people {
		return true
	}
	shares := ShareBill(cents, people)
	return shares[i] >= shares[j] && shares[i]-shares[j] <= 1
}

func RuleShareBillEqual(cents, people, i int) bool {
	return people < 1 || i < 0 || i >= people || ShareBill(cents, people)[i] == cents/people
}

func RuleLimitDiscountsInRange(percents []int, i int) bool {
	if i < 0 || i >= len(percents) {
		return true
	}
	p := LimitDiscounts(percents)[i]
	return p >= 0 && p <= 100
}

func RuleStampsForFifty(euros int) bool {
	return euros < 50 || StampsFor(euros) == 5
}
