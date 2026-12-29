package x

import "errors"

// Functions with many checks in a row. Their model leaves out the checks that
// cannot fail and joins the others, so each one here can still panic somewhere.

func Long0(a [8]byte, xs []byte) ([8]byte, int) {
	var b [8]byte
	n := 0
	b[0] = byte(int(a[5]) / (int(a[2]) + 1))
	b[1] = a[0] ^ byte(1)
	b[2] = t[a[5]&31]
	n += int(xs[1]) - int(a[1])
	b[4] = t[a[1]>>3]
	b[5] = a[6] ^ byte(5)
	b[6] = t[a[3]>>3]
	b[7] = a[6] ^ byte(7)
	b[0] = t[a[2]&31]
	b[1] = byte(int(a[1]) / (int(a[4]) + 1))
	b[2] = t[a[2]>>3]
	b[3] = t[a[3]>>3]
	b[4] = t[a[1]&31]
	n += int(xs[1]) - int(a[6])
	b[a[1]&15] = 7
	b[6] = t[a[7]&31]
	b[7] = t[a[2]>>3]
	b[0] = byte(int(a[4]) / (int(a[7]) + 1))
	b[1] = a[7] ^ byte(17)
	b[2] = xs[0] + a[1]
	b[3] = a[2] ^ byte(19)
	b[4] = byte(int(a[1]) / (int(a[5]) + 1))
	n += int(xs[2]) - int(a[7])
	n += int(xs[0])
	return b, n
}

func Long1(a [8]byte, xs []byte) ([8]byte, int) {
	var b [8]byte
	n := 0
	n += int(xs[1]) - int(a[1])
	b[1] = byte(int(a[1]) / (int(a[0]) + 1))
	b[2] = byte(int(a[4]) / (int(a[7]) + 1))
	n += int(xs[0]) - int(a[5])
	b[4] = a[5] ^ byte(4)
	b[5] = xs[0] + a[7]
	n += int(t[a[2]&63])
	n += int(xs[1]) - int(a[3])
	n += int(xs[0]) - int(a[1])
	n += int(xs[0]) - int(a[4])
	b[1] = byte(int(a[4]) / (int(a[6]) + 1))
	b[2] = a[6] ^ byte(10)
	b[3] = byte(int(a[2]) / (int(a[2]) + 1))
	b[4] = t[a[3]>>3]
	b[5] = a[2] ^ byte(13)
	b[6] = xs[2] + a[2]
	b[7] = t[a[5]>>3]
	b[0] = t[a[0]>>3]
	n += int(xs[1]) - int(a[6])
	n += int(xs[2]) - int(a[7])
	b[3] = t[a[0]&31]
	b[4] = xs[0] + a[7]
	b[5] = t[a[0]>>3]
	n += int(xs[1])
	return b, n
}

func Long2(a [8]byte, xs []byte) ([8]byte, int) {
	var b [8]byte
	n := 0
	b[0] = t[a[2]>>3]
	b[1] = t[a[0]>>3]
	b[2] = xs[2] + a[6]
	b[3] = a[5] ^ byte(3)
	n += int(xs[1]) - int(a[7])
	b[5] = t[a[7]&31]
	b[6] = xs[2] + a[1]
	b[7] = a[7] ^ byte(7)
	b[0] = byte(int(a[3]) / (int(a[5]) + 1))
	b[1] = a[0] ^ byte(9)
	b[2] = xs[0] + a[4]
	b[3] = t[a[3]&31]
	b[4] = byte(int(a[3]) / (int(a[3]) + 1))
	n += int(xs[2]) - int(a[3])
	n += int(a[3]) / int(a[4]&3)
	b[6] = xs[0] + a[5]
	b[7] = byte(int(a[7]) / (int(a[4]) + 1))
	b[0] = xs[2] + a[5]
	b[1] = a[5] ^ byte(17)
	b[2] = xs[0] + a[3]
	b[3] = t[a[3]>>3]
	b[4] = xs[2] + a[0]
	b[5] = byte(int(a[1]) / (int(a[1]) + 1))
	n += int(xs[2])
	return b, n
}

func Long3(a [8]byte, xs []byte) ([8]byte, int) {
	var b [8]byte
	n := 0
	n += int(xs[0]) - int(a[7])
	n += int(xs[2]) - int(a[1])
	b[2] = a[7] ^ byte(2)
	b[3] = a[2] ^ byte(3)
	b[4] = t[a[2]&31]
	b[5] = t[a[7]>>3]
	n += int(xs[a[5]&7])
	b[6] = byte(int(a[2]) / (int(a[0]) + 1))
	b[7] = t[a[1]&31]
	b[0] = t[a[3]&31]
	b[1] = xs[2] + a[4]
	b[2] = a[4] ^ byte(10)
	b[3] = t[a[5]>>3]
	b[4] = t[a[6]&31]
	b[5] = t[a[0]>>3]
	b[6] = t[a[0]&31]
	b[7] = a[7] ^ byte(15)
	b[0] = t[a[5]>>3]
	b[1] = xs[0] + a[0]
	n += int(xs[2]) - int(a[1])
	b[3] = xs[1] + a[0]
	b[4] = t[a[3]>>3]
	b[5] = t[a[7]>>3]
	n += int(xs[0])
	return b, n
}

func Long4(a [8]byte, xs []byte) ([8]byte, int) {
	var b [8]byte
	n := 0
	b[0] = t[a[4]&31]
	n += int(xs[1]) - int(a[1])
	b[2] = t[a[5]&31]
	b[3] = byte(int(a[6]) / (int(a[1]) + 1))
	b[4] = byte(int(a[4]) / (int(a[1]) + 1))
	b[5] = t[a[5]&31]
	b[6] = a[7] ^ byte(6)
	b[7] = byte(int(a[6]) / (int(a[7]) + 1))
	n += int(xs[2]) - int(a[2])
	b[1] = t[a[6]&31]
	b[2] = byte(int(a[5]) / (int(a[5]) + 1))
	b[3] = t[a[5]>>3]
	b[4] = a[7] ^ byte(12)
	b[5] = t[a[6]>>3]
	ys := xs[:len(xs)/2]
	b[7] = ys[1]
	b[6] = t[a[4]&31]
	b[7] = xs[1] + a[1]
	b[0] = t[a[0]&31]
	b[1] = t[a[6]&31]
	b[2] = xs[0] + a[7]
	b[3] = a[0] ^ byte(19)
	b[4] = a[4] ^ byte(20)
	b[5] = t[a[4]&31]
	n += int(xs[1])
	return b, n
}

func Long5(a [8]byte, xs []byte) ([8]byte, int) {
	var b [8]byte
	n := 0
	n += int(xs[0]) - int(a[4])
	n += int(xs[2]) - int(a[5])
	b[2] = t[a[4]>>3]
	b[3] = xs[0] + a[3]
	b[4] = xs[0] + a[0]
	n += int(xs[1]) - int(a[3])
	n += pick(xs, int(a[0]&3))
	b[6] = a[2] ^ byte(6)
	b[7] = a[4] ^ byte(7)
	n += int(xs[0]) - int(a[7])
	n += int(xs[2]) - int(a[6])
	b[2] = t[a[6]&31]
	b[3] = byte(int(a[3]) / (int(a[5]) + 1))
	b[4] = a[2] ^ byte(12)
	b[5] = byte(int(a[2]) / (int(a[0]) + 1))
	b[6] = a[4] ^ byte(14)
	b[7] = byte(int(a[1]) / (int(a[6]) + 1))
	b[0] = xs[2] + a[4]
	b[1] = t[a[0]&31]
	b[2] = xs[0] + a[4]
	b[3] = xs[2] + a[5]
	b[4] = t[a[3]&31]
	b[5] = xs[0] + a[5]
	n += int(xs[2])
	return b, n
}

const t = "0123456789ABCDEFGHJKMNPQRSTVWXYZ"

func pick(xs []byte, i int) int { return int(xs[i]) }

var errSize = errors.New("size")

func write(a [5]byte, to []byte) error {
	if len(to) < 7 {
		return errSize
	}
	to[0], to[1], to[2] = t[a[0]>>3], t[(a[0]&7)<<2|a[1]>>6], t[(a[1]&62)>>1]
	to[3], to[4], to[5] = t[(a[1]&1)<<4|a[2]>>4], t[(a[2]&15)<<1|a[3]>>7], t[(a[3]&124)>>2]
	to[6] = t[(a[3]&3)<<3|a[4]>>5]
	to[7] = t[a[4]&31]
	to[0], to[1], to[2] = to[2], to[0], to[1]
	to[4], to[5], to[6] = to[5], to[6], to[4]
	return nil
}

func Write(a [5]byte, n uint8) (string, bool) {
	to := make([]byte, n%10)
	err := write(a, to)
	return string(to), err == nil
}
