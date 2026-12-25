package shop

func RuleMailerHost(host string) bool { return NewMailer(WithHost(host)).Host() == host }

func RuleMailerRetries(host string, n int) bool {
	return NewMailer(WithRetries(n), WithHost(host)).retries <= 10
}

func RuleMailerSecure(host string, n int) bool {
	return NewMailer(WithHost(host), WithRetries(n)).secure
}

func RuleLastHostWins(a, b string) bool {
	m := NewMailer(WithHost(a), Insecure(), WithHost(b))
	return m.host == b && !m.secure
}

func RuleReadPair(a, b byte) bool {
	t := &Tape{data: []byte{a, b}}
	n, err := ReadPair(t.Next)
	return err == nil && byte(n>>8) == a && byte(n) == b
}

func RuleShortTapeFails(data []byte) bool {
	t := &Tape{data: data}
	_, err := ReadPair(t.Next)
	return (err != nil) == (len(data) < 2)
}

func RuleProductName(name string) bool {
	return (CheckProductName(name) == nil) == (name != "" && len(name) < 40)
}

func RulePricesUpTo(prices []int, limit int) bool {
	for _, price := range PricesUpTo(prices, limit) {
		if price > limit {
			return false
		}
	}
	return true
}

func RulePricesKept(prices []int, limit int) bool {
	return len(PricesUpTo(prices, limit)) <= len(prices)
}

func RulePriceAbove(prices []int, limit, i int) bool {
	if i < 0 || i >= len(prices) || prices[i] <= limit {
		return true
	}
	return HasPriceAbove(prices, limit)
}

func RuleRetriesNotNegative(n int) bool { return NewMailer(WithRetries(n)).retries >= 0 }
