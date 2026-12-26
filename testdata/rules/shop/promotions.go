package shop

// Promotion lowers a price. Its unexported method keeps other packages from
// adding kinds of promotions.
type Promotion interface {
	Apply(cents int64) int64
	Label() string
	isPromotion()
}

type PercentOff struct{ Percent int64 }
type AmountOff struct{ Cents int64 }
type NoPromotion struct{}

func (*PercentOff) isPromotion()  {}
func (*AmountOff) isPromotion()   {}
func (*NoPromotion) isPromotion() {}

func (d *PercentOff) Apply(cents int64) int64 {
	if d == nil || cents < 0 || d.Percent < 0 || d.Percent > 100 {
		return cents
	}
	return cents - cents/100*d.Percent
}

func (d *AmountOff) Apply(cents int64) int64 {
	if d == nil || cents < d.Cents {
		return cents
	}
	return cents - d.Cents
}

func (*NoPromotion) Apply(cents int64) int64 { return cents }

func (*PercentOff) Label() string  { return "percent" }
func (*AmountOff) Label() string   { return "amount" }
func (*NoPromotion) Label() string { return "" }

// PriceAfter applies a promotion if there is one.
func PriceAfter(d Promotion, cents int64) int64 {
	if d == nil {
		return cents
	}
	return d.Apply(cents)
}

// Labeled counts the promotions that a receipt mentions.
func Labeled(ds []Promotion) int {
	n := 0
	for _, d := range ds {
		if d != nil && d.Label() != "" {
			n++
		}
	}
	return n
}
