package shop

import "slices"

func RuleDelayParcelsCounted(hours []float64) bool {
	return ReportDelays(hours).Parcels <= len(hours)
}

func RuleDelayMedianInside(hours []float64) bool {
	r := ReportDelays(hours)
	return r.Least <= r.Median && r.Median <= r.Most
}

func RuleDelayLateCounted(hours []float64) bool {
	r := ReportDelays(hours)
	return 0 <= r.Late && r.Late <= r.Parcels
}

func RuleCapDelayInRange(hours float64) bool {
	c := CapDelay(hours)
	return 0 <= c && c <= 168
}

func RuleCapDelayInOrder(a, b float64) bool {
	return !(a <= b) || CapDelay(a) <= CapDelay(b)
}

func RuleWeightClassInRange(grams int) bool {
	c := WeightClass(grams)
	return 0 <= c && c <= 4
}

func RuleWeightClassGrows(a, b int) bool {
	return a > b || WeightClass(a) <= WeightClass(b)
}

func RuleRecentOrdersFalling(ids []int, i int) bool {
	out := RecentOrders(ids)
	return i < 0 || i >= len(out)-1 || out[i] > out[i+1]
}

func RuleRecentOrdersShorter(ids []int) bool { return len(RecentOrders(ids)) <= len(ids) }

func RuleRecentOrdersKeepAll(ids []int, id int) bool {
	return slices.Contains(RecentOrders(ids), id) == slices.Contains(ids, id)
}

func RuleRecentOrdersSameLength(ids []int) bool { return len(RecentOrders(ids)) == len(ids) }

func RuleTopicNotTaken(a Announcements, topic string) bool {
	return a.CheckTopic(topic) != TopicFine || topic != "" && len(topic) <= 40
}

func RuleTopicMuted(a Announcements, topic string) bool {
	return !a.muted || a.CheckTopic(topic) == TopicMuted
}

func RuleTopicCrowded(a Announcements, topic string) bool {
	return a.limit <= 0 || len(a.listeners) < a.limit || a.CheckTopic(topic) != TopicFine
}

func RuleTopicListenerKnown(a Announcements, topic string) bool {
	_, taken := a.listeners[topic]
	return !taken || a.CheckTopic(topic) != TopicFine
}

func RuleNoFeesNoCharge(a Announcements, topic string) bool {
	return a.FeeCount() != 0 || !a.Charges(topic)
}
