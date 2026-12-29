package shop

import (
	"slices"
	"time"
)

func RuleLineupKeepsAll(times []time.Time, t time.Time) bool {
	l := Lineup{Times: slices.Clone(times)}
	l.Add(t)
	return len(l.Times) >= len(times)
}

func RuleLineupStaysInOrder(times []time.Time, t time.Time) bool {
	l := Lineup{Times: slices.Clone(times)}
	l.Add(t)
	return !PickupsInOrder(times) || PickupsInOrder(l.Times)
}

func RuleLineupNoDoubles(times []time.Time, t time.Time) bool {
	l := Lineup{Times: slices.Clone(times)}
	l.Add(t)
	return !PickupsInOrder(times) || len(l.Times) == len(times)+1
}

func RuleMovedIsThere(ids []int, at, id int) bool {
	return at < 0 || at > len(ids) || Moved(ids, at, id)[at] == id
}

func RuleMovedPushesBack(ids []int, at, id int) bool {
	return at < 0 || at >= len(ids) || Moved(ids, at, id)[at+1] == ids[at]
}

func RuleMovedKeepsFront(ids []int, at, id int) bool {
	return at < 1 || at > len(ids) || Moved(ids, at, id)[0] == ids[0]
}

func RuleOncePerMomentShortens(times []time.Time) bool {
	return len(OncePerMoment(times)) <= len(times)
}

func RuleOncePerMomentSameLength(times []time.Time) bool {
	return len(OncePerMoment(times)) == len(times)
}

func RuleMovedKeepsNumber(ids []int, at, id, k int) bool {
	return at < 0 || at > len(ids) || k < 0 || k >= at || Moved(ids, at, id)[k] == ids[k]
}

func RuleMovedShiftsRest(ids []int, at, id, k int) bool {
	return at < 0 || k < at || k >= len(ids) || Moved(ids, at, id)[k+1] == ids[k]
}

func RuleMovedAddsOne(ids []int, at, id int) bool {
	return at < 0 || at > len(ids) || len(Moved(ids, at, id)) == len(ids)+1
}
