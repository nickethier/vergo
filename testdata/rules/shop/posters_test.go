package shop

import "unicode/utf8"

func RulePosterKeepsOptions(width, height, cents, percent int, title, currency string) bool {
	p := NewPoster(width, height, WithPrice(cents, currency), WithTitle(title), WithDiscount(percent))
	want := title
	if want == "" {
		want = "Offer"
	}
	price, unit := p.Price()
	return p.Width() == width && p.Height() == height && p.Title() == want && price == cents && unit == currency &&
		p.Discount() >= 0 && p.Discount() <= 100 && p.Margin() >= 10
}

func RulePosterDiscountAsGiven(width, percent int) bool {
	return NewPoster(width, width, WithDiscount(percent)).Discount() == percent
}

func RulePosterLineFits(s string, limit int) bool {
	line := PosterLine(s, limit)
	return utf8.ValidString(line) && len(line) <= max(limit, 0)
}
