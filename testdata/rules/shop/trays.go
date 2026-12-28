package shop

import "math/bits"

// Trays has one bit for each tray of the coffee machine. A set bit means that
// the tray is in use.
type Trays struct{ words []uint64 }

// NewTrays makes n empty trays.
func NewTrays(n uint16) *Trays { return &Trays{make([]uint64, (int(n)+63)/64)} }

// Fill sets the counter of a drink, which has width bits from bit pos on.
// It has to fit in one word.
func (t *Trays) Fill(pos uint64, width uint8, count uint64) {
	mask := uint64(1)<<width - 1
	t.words[pos>>6] = t.words[pos>>6]&^(mask<<(pos&63)) | (count&mask)<<(pos&63)
}

// Count reads such a counter.
func (t *Trays) Count(pos uint64, width uint8) uint64 {
	return t.words[pos>>6] >> (pos & 63) & (1<<width - 1)
}

// CrateSize returns the size of the smallest crate for n items. Sizes are powers of two.
func CrateSize(n uint64) uint64 {
	if n <= 1 {
		return 1
	}
	return 1 << bits.Len64(n-1)
}

// AddUsed adds up counters. It fails if the sum does not fit.
func AddUsed(a, b uint32) (uint32, bool) {
	sum, carry := bits.Add32(a, b, 0)
	return sum, carry == 0
}
