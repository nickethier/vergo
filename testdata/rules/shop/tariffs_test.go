package shop

import "slices"

func RuleCarryingHas(t Carrier, grams int, o PriceStep) bool {
	return slices.Contains(t.Carrying(grams).Offers, o) == (o.Grams >= grams && slices.Contains(t.Offers, o))
}

func RuleHasPriceSorted(prices []int, cents int) bool {
	return !slices.IsSorted(prices) || HasPrice(prices, cents) == slices.Contains(prices, cents)
}

func RuleHasPriceAnyOrder(prices []int, cents int) bool {
	return HasPrice(prices, cents) == slices.Contains(prices, cents)
}

func RuleAddPriceSorted(prices []int, cents int) bool {
	return !slices.IsSorted(prices) || slices.IsSorted(AddPrice(prices, cents))
}
