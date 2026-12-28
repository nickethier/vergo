package main

import "testing"

const rejoinSource = `package pay

import "strings"

// letters returns the part without the digits at its end.
func letters(part string) string {
	for len(part) > 0 && part[len(part)-1] >= '0' && part[len(part)-1] <= '9' {
		part = part[:len(part)-1]
	}
	return part
}

// Family returns the name of a till without the first part that ends with a
// number, and without what follows it, as in "north-hall" for "north-hall-12-b".
func Family(till string) string {
	parts := strings.Split(till, "-")
	for i, part := range parts {
		if letters(part) != part {
			return strings.Join(parts[:i], "-")
		}
	}
	return till
}

// Room returns the first n parts of the name of a shelf.
func Room(shelf string, n int) string {
	parts := strings.Split(shelf, "/")
	if n < 0 || n > len(parts) {
		return shelf
	}
	return strings.Join(parts[:n], "/")
}

// Search returns the first n parts and k bytes of the next one.
func Search(shelf string, n, k int) string {
	parts := strings.Split(shelf, "/")
	if n < 1 || n >= len(parts) || k < 0 || k > len(parts[n]) {
		return ""
	}
	return strings.Join(parts[:n], "/") + "/" + parts[n][:k]
}
`

const rejoinTests = `package pay

import "strings"

func RuleFamilyStarts(till string) bool  { return strings.HasPrefix(till, Family(till)) }
func RuleFamilyShorter(till string) bool { return len(Family(till)) <= len(till) }
func RuleRoomStarts(shelf string, n int) bool {
	return strings.HasPrefix(shelf, Room(shelf, n))
}
func RuleRoomShorter(shelf string, n int) bool { return len(Room(shelf, n)) <= len(shelf) }

func RuleSearchStarts(shelf string, n, k int) bool {
	return strings.HasPrefix(shelf, Search(shelf, n, k))
}

func RuleFalseRoomEnds(shelf string, n int) bool { return strings.HasSuffix(shelf, Room(shelf, n)) }
func RuleFalseRoomShorter(shelf string, n int) bool {
	return n < 1 || len(Room(shelf, n)) < len(shelf)
}
`

// The first parts of a text that was split, joined again, start the text.
func TestRejoinRules(t *testing.T) {
	proveRules(t, rejoinSource, rejoinTests, 7)
}

const placedSource = `package pay

import "strings"

// Label writes where an item is.
func Label(shelf, item string) string { return "/" + shelf + "/" + item }

// Place reads a label.
func Place(label string) (shelf, item string) {
	i := strings.IndexByte(label[1:], '/')
	if i < 1 {
		panic("bad label")
	}
	return label[1 : i+1], label[i+2:]
}

func Header(name, value string) string { return name + ":" + value }
func Name(header string) int           { return strings.IndexByte(header, ':') }
`

const placedTests = `package pay

import "strings"

func RulePlaceNoLimit(shelf, item string) bool {
	if shelf == "" || strings.Contains(shelf, "/") {
		return true
	}
	s, i := Place(Label(shelf, item))
	return s == shelf && i == item
}
func RuleNameFound(name, value string) bool {
	h := Header(name, value)
	return strings.Contains(name, ":") || Name(h) == len(name)
}
func RuleNameEarly(name, value string) bool {
	h := Header(name, value)
	return Name(h) >= 0 && Name(h) <= len(name)
}

// The name can have the separator, too.
func RuleFalseNameFound(name, value string) bool {
	h := Header(name, value)
	return Name(h) == len(name)
}
`

// A search in a text that the code has just put together finds the separator.
func TestPlacedRules(t *testing.T) {
	proveRules(t, placedSource, placedTests, 4)
}
