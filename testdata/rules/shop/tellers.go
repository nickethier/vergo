package shop

// Purse is the money of one customer in a branch.
type Purse struct {
	Cents int
	Moves int
}

func (p *Purse) put(cents int) {
	p.Cents += cents
	p.Moves++
}

// take leaves the purse alone if it holds too little.
func (p *Purse) take(cents int) bool {
	if cents < 0 || cents > p.Cents {
		return false
	}
	p.Cents -= cents
	p.Moves++
	return true
}

// Branch keeps a purse for each customer.
type Branch struct {
	Purses  []Purse
	Refused int
}

// PayIn puts money in the purse of customer i.
func (b *Branch) PayIn(i, cents int) { b.Purses[i].put(cents) }

// PayOut reports whether customer i had enough, and counts the others.
func (b *Branch) PayOut(i, cents int) bool {
	if !b.Purses[i].take(cents) {
		b.Refused++
		return false
	}
	return true
}

// Hand moves money from one customer to another if there is enough.
func (b *Branch) Hand(from, to, cents int) bool {
	if !b.Purses[from].take(cents) {
		return false
	}
	b.Purses[to].put(cents)
	return true
}
