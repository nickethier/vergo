// Package indexes reads collections with indexes of every integer type.
package indexes

type Reader struct {
	Data []byte
	Pos  int64
}

func Int8(xs []int, i int8) int           { return xs[i] }
func Int16(xs []string, i int16) string   { return xs[i] }
func Int32(xs []byte, i int32) byte       { return xs[i] }
func Int64(xs []byte, i int64) byte       { return xs[i] }
func Uint(xs []uint64, i uint) uint64     { return xs[i] }
func Uint8(s string, i uint8) byte        { return s[i] }
func Uint16(a [3]uint16, i uint16) uint16 { return a[i] }
func Uint32(xs []byte, i uint32) byte     { return xs[i] }
func Uint64(s string, i uint64) byte      { return s[i] }

// Word finds the word of a bit set that holds a bit.
func Word(words []uint64, bit uint64) uint64 { return words[bit>>6] }

func (r Reader) Next() (byte, bool) {
	if r.Pos >= int64(len(r.Data)) {
		return 0, false
	}
	return r.Data[r.Pos], true
}

// Count reads through an unsigned counter.
func Count(xs []int) (n int) {
	for i := uint32(0); i < uint32(len(xs)); i++ {
		if xs[i] > 0 {
			n++
		}
	}
	return n
}

// After slices a string at an unsigned position.
func After(s string, i uint) string { return s[i:] }

// Made converts a size.
func Made(n uint) int {
	if n > 4 {
		return 0
	}
	return len(make([]bool, n))
}
