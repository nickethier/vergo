// Package composition freezes the Milestone 11 discovery baseline.
package composition

func At(s []uint64, i int) uint64                        { return s[i] }
func Flip(s []uint64, i int)                             { s[i] ^= 1 }
func Zero(s []uint64, i int)                             { s[i] = 0 }
func Sum(a, b int32) int32                               { return a + b }
func Count(s []uint64) int                               { return len(s) }
func Narrow(x int16) uint8                               { return uint8(x) }
func Mask(x, m uint16) uint16                            { return x &^ m }
func Pair(x int8, y uint16, z bool) (int8, uint16, bool) { return x, y, z }
func Read(s []uint64, i int) (uint64, bool) {
	if i < 0 || i >= len(s) {
		return 0, false
	}
	return s[i], true
}
func Inc(s []uint64, i int, d uint64) uint64 { old := s[i]; s[i] += d; return old }
func Word(x uintptr) uintptr                 { return x + 1 }
func Split(x, y int64) (int64, int64)        { return x / y, x % y }
