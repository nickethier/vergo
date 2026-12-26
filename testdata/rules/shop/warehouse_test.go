package shop

import "strings"

func RuleSpotKeysDiffer(a, b Spot) bool    { return a == b || a.Key() != b.Key() }
func RuleSpotSpreadDiffers(a, b Spot) bool { return a == b || a.Spread() != b.Spread() }
func RuleChecksumSeesByte(sum uint64, a, b byte) bool {
	return a == b || Checksum(sum, a) != Checksum(sum, b)
}
func RuleOrderLabelsDiffer(a, b int) bool      { return a == b || OrderLabel(a) != OrderLabel(b) }
func RulePhotoNameHasNoSlash(path string) bool { return !strings.Contains(PhotoName(path), "/") }

func RuleSellableHasStock(lines []Line) bool {
	for _, l := range Sellable(lines) {
		if l.Count <= 0 {
			return false
		}
	}
	return true
}

func RuleCountsInOrder(lines []Line) bool {
	counts := Counts(lines)
	for i, l := range lines {
		if counts[i] != l.Count {
			return false
		}
	}
	return true
}
