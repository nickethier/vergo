package shop

import "errors"

func RuleReserveNotMore(w Warehouse, sku string, want int) bool {
	n, err := Reserve(w, sku, want)
	return n >= 0 && n <= max(want, 0) && (err == nil || n == 0)
}

func RuleReserveSame(w Warehouse, sku string, want int) bool {
	first, _ := Reserve(w, sku, want)
	second, _ := Reserve(w, sku, want)
	return first == second
}

func RuleReserveRetryNotMore(w Warehouse, sku string, want, tries int) bool {
	n, err := ReserveRetry(w, sku, want, tries)
	return n >= 0 && n <= max(want, 0) && (err == nil || n == 0)
}

func RuleQuoteInRange(q Quotes, sku string) bool {
	if q.most < 0 {
		return true
	}
	cents := q.Quote(sku)
	return cents >= 0 && cents <= q.most
}

func RuleTurnstileNeverNegative(t Turnstile) bool {
	if t.left < 0 {
		return true
	}
	t.Allow()
	t.Allow()
	return t.left >= 0
}

func RuleTurnstileAllowsNew(t Turnstile) bool {
	before := t.since
	ok := t.Allow()
	return ok || t.since == before
}

func RuleOfferInRange(o Offer) bool {
	n := o.Discount()
	return n >= 0 && n <= 100
}

func RuleAlarmWaits(a Alarm) bool {
	last := a.last
	return !a.Ring() || a.last.Sub(last) >= a.every
}

func RuleAlarmKeepsTime(a Alarm) bool {
	last := a.last
	return a.Ring() || a.last.Equal(last)
}

func RuleAlarmRingsOnce(a Alarm) bool { return !a.Ring() || !a.Ring() }

func RuleStockedHidesUnknown(w Warehouse, sku string) bool {
	_, err := Stocked(w, sku)
	return !errors.Is(err, ErrUnknownItem)
}

func RuleStockedError(w Warehouse, sku string) bool {
	ok, err := Stocked(w, sku)
	return err == nil || !ok
}
