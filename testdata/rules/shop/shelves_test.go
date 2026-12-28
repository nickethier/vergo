package shop

import (
	"strconv"
	"strings"
	"unicode/utf8"
)

func RuleRangeStartsCode(code string) bool {
	return strings.HasPrefix(code, RangeOf(code))
}

func RulePlaceLabelReadsBack(shelf, item string) bool {
	if shelf == "" || strings.Contains(shelf, "/") {
		return true
	}
	s, i := ReadPlaceLabel(PlaceLabel(shelf, item))
	return s == shelf && i == item
}

// A shelf can have a slash in its name.
func RulePlaceLabelKeepsShelf(shelf, item string) bool {
	if shelf == "" || shelf[0] == '/' {
		return true
	}
	s, _ := ReadPlaceLabel(PlaceLabel(shelf, item))
	return s == shelf
}

func RuleShortTitleIsText(title string, most int) bool {
	return !utf8.ValidString(title) || utf8.ValidString(ShortTitle(title, most))
}

func RuleNumberSwitchesOn(n int) bool {
	return SwitchedOn(strconv.Itoa(n)) == (n != 0)
}
