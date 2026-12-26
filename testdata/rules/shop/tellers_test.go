package shop

func RulePayInOnlyThatPurse(b Branch, i, other, cents int) bool {
	if i < 0 || i >= len(b.Purses) || other < 0 || other >= len(b.Purses) || other == i {
		return true
	}
	before := b.Purses[other]
	b.PayIn(i, cents)
	return b.Purses[other] == before
}

func RulePayInCounted(b Branch, i, cents int) bool {
	if i < 0 || i >= len(b.Purses) {
		return true
	}
	before := b.Purses[i]
	b.PayIn(i, cents)
	return b.Purses[i].Cents == before.Cents+cents && b.Purses[i].Moves == before.Moves+1
}

func RulePayOutNeverNegative(b Branch, i, cents int) bool {
	if i < 0 || i >= len(b.Purses) || b.Purses[i].Cents < 0 {
		return true
	}
	b.PayOut(i, cents)
	return b.Purses[i].Cents >= 0
}

func RuleHandKeepsTotal(b Branch, from, to, cents int) bool {
	if from < 0 || from >= len(b.Purses) || to < 0 || to >= len(b.Purses) || from == to {
		return true
	}
	total := b.Purses[from].Cents + b.Purses[to].Cents
	b.Hand(from, to, cents)
	return b.Purses[from].Cents+b.Purses[to].Cents == total
}

func RuleHandAlwaysWorks(b Branch, from, to, cents int) bool {
	if from < 0 || from >= len(b.Purses) || to < 0 || to >= len(b.Purses) {
		return true
	}
	return b.Hand(from, to, cents)
}
