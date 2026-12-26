package shop

import "slices"

func RulePricesInOrder(prices []int) bool { return slices.IsSorted(SortedPrices(prices)) }

func RulePricesInOrderAnywhere(prices []int, i, j int) bool {
	sorted := SortedPrices(prices)
	return i < 0 || i > j || j >= len(sorted) || sorted[i] <= sorted[j]
}

func RuleSamePrices(prices []int, price int) bool {
	return len(SortedPrices(prices)) == len(prices) &&
		slices.Contains(SortedPrices(prices), price) == slices.Contains(prices, price)
}

func timesListed(prices []int, price int) int {
	n := 0
	for _, p := range prices {
		if p == price {
			n++
		}
	}
	return n
}

func RuleSamePriceCounts(prices []int, price int) bool {
	return timesListed(SortedPrices(prices), price) == timesListed(prices, price)
}

func RuleSortedPricesTwice(prices []int) bool {
	return slices.Equal(SortedPrices(SortedPrices(prices)), SortedPrices(prices))
}

func RuleLowestPriceFirst(prices []int, i int) bool {
	return i < 0 || i >= len(prices) || SortedPrices(prices)[0] <= prices[i]
}

func RuleMedianIsAPrice(prices []int) bool {
	return len(prices) == 0 || slices.Contains(prices, MedianPrice(prices))
}

func RuleBestReviewsLimit(reviews []Review, n int) bool {
	return n < 0 || len(BestReviews(reviews, n)) <= n
}

func RuleBestReviewsOrder(reviews []Review, n int) bool {
	best := BestReviews(reviews, n)
	for i := 1; i < len(best); i++ {
		if best[i-1].Stars < best[i].Stars {
			return false
		}
	}
	return true
}

func RuleBestReviewFirst(reviews []Review, n, i int) bool {
	best := BestReviews(reviews, n)
	return i < 0 || i >= len(reviews) || len(best) == 0 || best[0].Stars >= reviews[i].Stars
}

func RuleByAuthorOrder(reviews []Review, i int) bool {
	sorted := ByAuthor(reviews)
	if i <= 0 || i >= len(sorted) {
		return true
	}
	a, b := sorted[i-1], sorted[i]
	return a.Author < b.Author || a.Author == b.Author && a.Stars >= b.Stars
}

func RuleByAuthorKeepsReviews(reviews []Review, r Review) bool {
	return slices.Contains(ByAuthor(reviews), r) == slices.Contains(reviews, r)
}

func RuleAuthorNamesSorted(reviews []Review) bool { return slices.IsSorted(AuthorNames(reviews)) }

func RulePriceBoardArranged(prices []int, i int) bool {
	b := PriceBoard{prices: slices.Clone(prices)}
	b.Arrange()
	return len(b.prices) == len(prices) && (i <= 0 || i >= len(prices) || b.prices[i-1] <= b.prices[i])
}

// RuleBestReviewsTies is false: sort.Slice can put reviews with the same stars
// in any order.
func RuleBestReviewsTies(reviews []Review, i int) bool {
	best := BestReviews(reviews, len(reviews))
	return i <= 0 || i >= len(best) || best[i-1].Stars != best[i].Stars || best[i-1].Author <= best[i].Author
}
