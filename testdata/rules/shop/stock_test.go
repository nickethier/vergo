package shop

func RuleStockPercentInRange(left, full int) bool {
	if left < 0 || left > full {
		return true // a shelf cannot hold this
	}
	p := StockPercent(left, full)
	return p >= 0 && p <= 100
}

func RuleFullStockIsAll(full int) bool { return full <= 0 || StockPercent(full, full) == 100 }

func RuleStockPercentGrows(a, b, full int) bool {
	return a < 0 || a > b || b > full || StockPercent(a, full) <= StockPercent(b, full)
}

func RuleStockPercentsAddUp(left, full int) bool {
	return left < 0 || left > full || full == 0 || StockPercent(left, full)+StockPercent(full-left, full) == 100
}
