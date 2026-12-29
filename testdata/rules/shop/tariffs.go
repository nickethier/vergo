package shop

import "slices"

// PriceStep is what a carrier asks for parcels up to a weight.
type PriceStep struct{ Grams, Cents int }

// Carrier holds the offers of one carrier for parcels.
type Carrier struct {
	Name   string
	Offers []PriceStep
}

// Carrying leaves only the offers for a parcel of the given weight.
func (t Carrier) Carrying(grams int) Carrier {
	var left []PriceStep
	for _, o := range t.Offers {
		if o.Grams >= grams {
			left = append(left, o)
		}
	}
	t.Offers = left
	return t
}

// HasPrice looks a price up in a sorted list.
func HasPrice(prices []int, cents int) bool {
	_, ok := slices.BinarySearch(prices, cents)
	return ok
}

// AddPrice puts a price where it belongs in a sorted list.
func AddPrice(prices []int, cents int) []int {
	i, _ := slices.BinarySearch(prices, cents)
	return slices.Insert(prices, i, cents)
}
