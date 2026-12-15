// Package collections exercises typed scalar windows and array values.
package collections

type Words []uint16

func ByteAt(b []byte, i int) byte { return b[i] }

func WordAt(w Words, i int) uint16 { return w[i] }

func Little(b []byte) uint16 {
	_ = b[1]
	return uint16(b[0]) | uint16(b[1])<<8
}

func Big(b []byte) uint16 {
	_ = b[1]
	return uint16(b[1]) | uint16(b[0])<<8
}

func Replace(a [4]byte, i int, v byte) ([4]byte, [4]byte) {
	updated := a
	updated[i] = v
	return a, updated
}

func Single(v byte) [4]byte {
	var a [4]byte
	a[2] = v
	return a
}
