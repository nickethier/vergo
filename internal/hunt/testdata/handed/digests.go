package handed

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"io"
)

func Sum(b []byte) [32]byte   { return sha256.Sum256(b) }
func First(b []byte) byte     { s := sha256.Sum256(b); return s[0] }
func Hex(b []byte) string     { return hex.EncodeToString(b) }
func HexSum(b []byte) string  { s := sha256.Sum256(b); return hex.EncodeToString(s[:]) }
func HexPart(b []byte) string { s := sha256.Sum256(b); return hex.EncodeToString(s[2:9]) }
func Parts(a string, b []byte, n int) string {
	h := sha256.New()
	io.WriteString(h, a)
	h.Write(b)
	fmt.Fprintf(h, "|%d|%s", n, a)
	return "k" + string(h.Sum([]byte("x")))
}
func Reset(a string, n int) (string, int) {
	h := sha256.New()
	h.Write([]byte(a))
	if n > 2 {
		h.Reset()
	}
	_, _ = h.Write([]byte{1})
	return hex.EncodeToString(h.Sum(nil)), h.Size() + h.BlockSize()
}
func Into(xs []string) [32]byte {
	h := sha256.New()
	for _, x := range xs {
		h.Write([]byte(x))
	}
	var sum [32]byte
	h.Sum(sum[:0])
	return sum
}
func Overwrite(a string) string {
	h := sha256.New()
	h.Write([]byte(a))
	var sum [32]byte
	sum[3] = 9
	h.Sum(sum[:0])
	x := hex.EncodeToString(sum[:4])
	sum[0] = 1
	return x + hex.EncodeToString(sum[:4])
}
func Same(a, b []byte) bool    { return sha256.Sum256(a) == sha256.Sum256(b) }
func Return(b []byte) []byte   { s := sha256.Sum256(b); return s[:] }
func Key(x [4]byte) string     { return hex.EncodeToString(x[1:3]) + string(x[:]) }
func Changed(x [4]byte) string { p := x[:]; p[0]++; return hex.EncodeToString(x[:]) }
func ChangedLate(x [4]byte) string {
	a := hex.EncodeToString(x[:])
	x[1] = 7
	return a + hex.EncodeToString(x[:])
}
