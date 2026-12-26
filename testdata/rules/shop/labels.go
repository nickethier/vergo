package shop

import (
	"fmt"
	"strings"
)

// PackingList writes one line for each item in a parcel.
func PackingList(items []string) string {
	var b strings.Builder
	for _, item := range items {
		b.WriteString("- ")
		b.WriteString(item)
		b.WriteByte('\n')
	}
	return b.String()
}

// ShelfLabel is the label on a shelf, such as "tea (12)".
func ShelfLabel(name string, count int) string {
	var b strings.Builder
	b.WriteString(name)
	if count > 0 {
		fmt.Fprintf(&b, " (%d)", count)
	}
	return b.String()
}

// PageAddress is the last part of the address of a product's page.
func PageAddress(name string) string {
	return strings.ReplaceAll(strings.ToLower(name), " ", "-")
}

// SearchWords splits what a customer typed into the search field.
func SearchWords(query string) []string {
	return strings.Fields(strings.ToLower(query))
}

func TagLine(tags []string) string { return strings.Join(tags, ", ") }

// Engraving reports how many characters go on a gift, which has a price for each.
func Engraving(text string) int { return len([]rune(text)) }

// Stars shows a review of 0 to 5 stars.
func Stars(n int) string { return strings.Repeat("*", min(max(n, 0), 5)) }
