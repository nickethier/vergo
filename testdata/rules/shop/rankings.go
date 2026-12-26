package shop

import (
	"cmp"
	"slices"
	"sort"
)

// Review is what a customer thinks of a product.
type Review struct {
	Author string
	Stars  int
	Text   string
}

// SortedPrices returns the prices from low to high.
func SortedPrices(prices []int) []int {
	out := slices.Clone(prices)
	slices.Sort(out)
	return out
}

// MedianPrice is the price in the middle, or 0 if there is none.
func MedianPrice(prices []int) int {
	sorted := SortedPrices(prices)
	if len(sorted) == 0 {
		return 0
	}
	return sorted[len(sorted)/2]
}

// BestReviews returns up to n reviews, those with most stars first.
func BestReviews(reviews []Review, n int) []Review {
	out := slices.Clone(reviews)
	sort.Slice(out, func(i, j int) bool { return out[i].Stars > out[j].Stars })
	if n >= 0 && len(out) > n {
		out = out[:n]
	}
	return out
}

// ByAuthor sorts reviews by author, and those of one author by stars.
func ByAuthor(reviews []Review) []Review {
	out := append([]Review(nil), reviews...)
	slices.SortStableFunc(out, func(a, b Review) int {
		if c := cmp.Compare(a.Author, b.Author); c != 0 {
			return c
		}
		return cmp.Compare(b.Stars, a.Stars)
	})
	return out
}

// AuthorNames lists who wrote the reviews, in the order of the alphabet.
func AuthorNames(reviews []Review) []string {
	var names []string
	for _, r := range reviews {
		names = append(names, r.Author)
	}
	sort.Strings(names)
	return names
}

// PriceBoard shows prices in an order.
type PriceBoard struct{ prices []int }

func (b *PriceBoard) Arrange() {
	sort.Slice(b.prices, func(i, j int) bool { return b.prices[i] < b.prices[j] })
}
