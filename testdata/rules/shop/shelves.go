package shop

import (
	"strconv"
	"strings"
	"unicode/utf8"
)

// trimNumber returns a part of a code without the digits at its end.
func trimNumber(part string) string {
	for len(part) > 0 && part[len(part)-1] >= '0' && part[len(part)-1] <= '9' {
		part = part[:len(part)-1]
	}
	return part
}

// RangeOf returns the product range of an item code, which ends before the first
// part with a number: "lamp-desk" for "lamp-desk-40w3-black".
func RangeOf(code string) string {
	parts := strings.Split(code, "-")
	for i, part := range parts {
		if trimNumber(part) != part {
			return strings.Join(parts[:i], "-")
		}
	}
	return code
}

// PlaceLabel says where an item is, as in "/A3/lamp".
func PlaceLabel(shelf, item string) string { return "/" + shelf + "/" + item }

// ReadPlaceLabel reads such a label. Labels come from a trusted printer.
func ReadPlaceLabel(label string) (shelf, item string) {
	i := strings.IndexByte(label[1:], '/')
	if i < 1 {
		panic("shop: bad label")
	}
	return label[1 : i+1], label[i+2:]
}

// ShortTitle cuts a title so that it fits on a shelf label.
func ShortTitle(title string, most int) string {
	if most < 0 {
		return ""
	}
	if len(title) <= most {
		return title
	}
	for most > 0 && !utf8.RuneStart(title[most]) {
		most--
	}
	return title[:most]
}

// SwitchedOn reads a setting. Any number except zero means yes.
func SwitchedOn(setting string) bool {
	if n, err := strconv.Atoi(setting); err == nil {
		return n != 0
	}
	return strings.EqualFold(setting, "yes")
}
