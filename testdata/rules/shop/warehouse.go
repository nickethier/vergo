package shop

import "strings"

// Spot is a place in the warehouse.
type Spot struct{ Aisle, Slot uint32 }

// Key packs the place into one word.
func (s Spot) Key() uint64 { return uint64(s.Aisle)<<32 | uint64(s.Slot) }

// Spread makes keys that are close to each other differ in many bits.
func (s Spot) Spread() uint64 {
	k := s.Key()
	k ^= k >> 33
	k *= 0xff51afd7ed558ccd
	k ^= k >> 33
	return k
}

// Checksum adds one byte to a checksum.
func Checksum(sum uint64, b byte) uint64 { return (sum ^ uint64(b)) * 0x100000001b3 }

// PhotoName is the last part of the path of a photo.
func PhotoName(path string) string {
	if i := strings.LastIndexByte(path, '/'); i >= 0 {
		return path[i+1:]
	}
	return path
}

// Sellable returns the lines that have something in stock.
func Sellable(lines []Line) []Line {
	var out []Line
	for _, l := range lines {
		if l.Count > 0 {
			out = append(out, l)
		}
	}
	return out
}

// Counts returns the number of items on each line, in the same order.
func Counts(lines []Line) []int {
	var out []int
	for _, l := range lines {
		out = append(out, l.Count)
	}
	return out
}
