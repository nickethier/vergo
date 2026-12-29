package shop

import (
	"math"
	"math/big"
	"slices"
	"sort"
)

// DelayReport says how late the parcels of one day came, in hours.
type DelayReport struct {
	Parcels int
	Least   float64
	Median  float64
	Most    float64
	Late    int // parcels that came more than a day late
}

// ReportDelays leaves out parcels without a time, which have a delay of NaN.
func ReportDelays(hours []float64) DelayReport {
	known := make([]float64, 0, len(hours))
	for _, h := range hours {
		if math.IsNaN(h) {
			continue
		}
		known = append(known, h)
	}
	var r DelayReport
	r.Parcels = len(known)
	if len(known) == 0 {
		return r
	}
	for _, h := range known {
		if h > 24 {
			r.Late++
		}
	}
	slices.Sort(known)
	r.Least = known[0]
	r.Most = known[len(known)-1]
	r.Median = known[len(known)/2]
	return r
}

// CapDelay keeps a delay between nothing and a week.
func CapDelay(hours float64) float64 {
	if math.IsNaN(hours) {
		return 0
	}
	return min(max(hours, 0), 168)
}

// weightSteps are the ends of the weight classes in grams.
var weightSteps = []int{100, 500, 2000, 10000}

// WeightClass returns 0 for the lightest class. A parcel at the end of a class
// still belongs to it.
func WeightClass(grams int) int { return sort.SearchInts(weightSteps, grams) }

// RecentOrders returns each number once, the latest first.
func RecentOrders(ids []int) []int {
	out := slices.Clone(ids)
	slices.Sort(out)
	out = slices.Compact(out)
	slices.Reverse(out)
	return out
}

// Announcements calls code that other packages register for a topic.
type Announcements struct {
	listeners map[string]func(string) error
	fees      map[string]*big.Int
	muted     bool
	limit     int
}

// Topics are the results of CheckTopic.
const (
	TopicFine    = ""
	TopicEmpty   = "topic is empty"
	TopicLong    = "topic is too long"
	TopicHidden  = "topic has a control character"
	TopicTaken   = "topic has a listener"
	TopicCrowded = "too many listeners"
	TopicMuted   = "announcements are off"
)

// CheckTopic says why the topic cannot get a listener now.
func (a Announcements) CheckTopic(topic string) string {
	if a.muted {
		return TopicMuted
	}
	if topic == "" {
		return TopicEmpty
	}
	if len(topic) > 40 {
		return TopicLong
	}
	for _, r := range topic {
		if r < ' ' || r == 0x7f {
			return TopicHidden
		}
	}
	if _, taken := a.listeners[topic]; taken {
		return TopicTaken
	}
	limit := a.limit
	if limit <= 0 {
		limit = 100
	}
	if len(a.listeners) >= limit {
		return TopicCrowded
	}
	return TopicFine
}

// Charges reports whether the topic has a fee. Any fee counts, also nil.
func (a Announcements) Charges(topic string) bool {
	_, ok := a.fees[topic]
	return ok && !a.muted
}

// FeeCount returns the number of topics with a fee.
func (a Announcements) FeeCount() int { return len(a.fees) }
