package shop

import "math"

// StockPercent is how much of the full shelf is left, as a whole percentage.
func StockPercent(left, full int) int {
	if full <= 0 {
		return 0
	}
	return int(math.Round(float64(left) / float64(full) * 100))
}
