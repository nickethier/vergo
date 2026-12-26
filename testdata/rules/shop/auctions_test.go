package shop

import "time"

func RuleHighestBidIsHighest(bids []Bid, i int) bool {
	return i < 0 || i >= len(bids) || HighestBid(bids).Cents >= bids[i].Cents
}

func RuleNoBidNoWinner(bids []Bid) bool { return (HighestBid(bids) == nil) == (len(bids) == 0) }

func RuleSpanCovers(prices []int) bool {
	s := SpanOf(prices)
	for _, p := range prices {
		if p < s.Low || p > s.High {
			return false
		}
	}
	return true
}

func RuleTrendCountsAll(changes []int) bool {
	t := TrendOf(changes)
	return t.Up+t.Down+t.Same == len(changes)
}

func RuleByteAfterNeedsData(data []byte, n int) bool {
	_, err := ByteAfter(data, n)
	return n < len(data) || err != nil
}

func RuleBidPauseInRange(try int) bool {
	return try < 0 || try > 10 || BidPause(try) >= 50*time.Millisecond && BidPause(try) < time.Hour
}

func RuleBidPausePositive(try int) bool { return try < 0 || BidPause(try) > 0 }

func RuleLotNumber(a, b byte) bool {
	n, err := LotNumber([]byte{a, b})
	return err == nil && n == int(a)*256+int(b)
}
