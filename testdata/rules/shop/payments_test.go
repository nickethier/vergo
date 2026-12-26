package shop

import "io"

func RuleNoMethodNoCard(c *Checkout) bool {
	return c.GetMethod() != nil || c.GetCard() == nil
}

func RuleCardCheckoutHasCard(total int64, number string) bool {
	card := NewCardCheckout(total, number).GetCard()
	return card != nil && card.Number == number
}

func RuleCoveredNotMore(c Checkout) bool {
	return c.TotalCents < 0 || Covered(c) <= c.TotalCents
}

func RuleCashCoversAll(total int64) bool {
	return Covered(Checkout{TotalCents: total, Method: CashPayment{}}) == total
}

func RuleCoveredNotNegative(c Checkout) bool {
	return c.TotalCents < 0 || Covered(c) >= 0
}

func RuleCardCheckoutsInRange(cs []Checkout) bool {
	n := CardCheckouts(cs)
	return n >= 0 && n <= len(cs)
}

func RuleSettingIntKept(n, fallback int64) bool {
	return SettingInt(n, fallback) == n
}

func RuleSettingFallback(v any, fallback int64) bool {
	switch v.(type) {
	case int, int64, bool:
		return true
	}
	return SettingInt(v, fallback) == fallback
}

func RuleSettingTextOnly(v any) bool {
	_, ok := v.(string)
	_, err := SettingText(v)
	return ok == (err == nil)
}

func RuleExportEnabled(w io.Writer) bool {
	return NewExport(w).Enabled() == (w != nil)
}
