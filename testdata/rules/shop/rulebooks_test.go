package shop

import "strings"

func RuleGiftMessageFits(message string, policy GiftPolicy) bool {
	return CheckGiftMessage(message, policy) != nil || len(message) > 0 && len(message) <= 120
}

func RuleGiftMessageLimit(message string, limit int) bool {
	err := CheckGiftMessage(message, GiftPolicy{MaxLength: limit})
	return err != nil || limit <= 0 || len(message) <= limit
}

func RuleGiftMessageGreeting(message, greeting string) bool {
	err := CheckGiftMessage(message, GiftPolicy{Greeting: greeting})
	return err != nil || strings.HasPrefix(message, greeting)
}

func RuleGiftMessageFirstProblem(policy GiftPolicy) bool {
	return CheckGiftMessage("", policy) == ErrNoMessage
}

func RuleQuietGiftMessage(message string) bool {
	err := CheckGiftMessage(message, GiftPolicy{Quiet: true})
	return err != nil || !strings.HasSuffix(message, "!")
}

func RuleDiscountNotNegative(o RuleOrder) bool {
	cents, _ := DiscountFor(o)
	return o.Cents <= 0 || o.Cents > 100_000_00 || cents >= 0
}

func RuleNoDiscountAbroad(o RuleOrder) bool {
	cents, _ := DiscountFor(o)
	return o.Country == "NL" || cents == 0
}

func RuleLargeDiscountIsNamed(o RuleOrder) bool {
	_, name := DiscountFor(o)
	return o.Country != "NL" || o.Cents <= 100_00 || name == "large"
}

func RuleCashCostsNothing(cents int) bool {
	total, err := PayBy("cash", cents)
	return err == nil && total == cents
}

func RuleUnknownPaymentRefused(method string, cents int) bool {
	_, err := PayBy(method, cents)
	return (err == nil) == (method == "cash" || method == "card" || method == "invoice")
}

func RuleSurchargeNotNegative(method string, cents int) bool {
	total, err := PayBy(method, cents)
	return err != nil || total >= cents
}

func RuleScanWithinLimit(command string, items, limit int, returns bool) bool {
	n := ScanBasket(command, items, limit, returns)
	return n >= 0 && n <= max(limit, 0)
}

func RuleScanAdds(items, limit int, returns bool) bool {
	return items < 0 || items >= limit || ScanBasket("add", items, limit, returns) == items+1
}

func RuleScanReturn(items int, returns bool) bool {
	want := items
	if returns && items > 0 {
		want--
	}
	return items < 0 || ScanBasket("return", items, 1000, returns) == min(want, 1000)
}

func RuleDeskKeepsFirstCommand(name string, items int) bool {
	d := NewScanDesk()
	first := d.On(name, func(n int) int { return n + 1 })
	second := d.On(name, func(n int) int { return n + 2 })
	return first == nil && second == ErrTaken && d.Scan(name, items) == items+1
}

func RuleClearEmptiesBasket(items, limit int) bool {
	return ScanBasket("clear", items, limit, false) == 0
}
