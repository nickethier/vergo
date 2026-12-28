package handed

import "crypto/sha256"

func BatchEarly(s store, xs []int) (sent int) {
	var batch []int
	for _, x := range xs {
		batch = append(batch, x)
		if len(batch) == 2 {
			_ = s.Save(batch)
			if x == 3 {
				continue
			}
			batch = nil
		}
		sent += len(batch)
	}
	return sent
}

func BatchLast(s store, xs []int) (last int) {
	var batch, old []int
	for _, x := range xs {
		batch = append(batch, x)
		if len(old) > 0 {
			last = old[0]
		}
		_ = s.Save(batch)
		old, batch = batch, nil
	}
	return last
}

func BatchCopy(s store, xs []int) (last int) {
	for i := range xs {
		_ = s.Save(append([]int(nil), xs[i:]...))
		last += xs[i]
	}
	return last
}

func HashEach(xs []string) (string, int) {
	n := 0
	out := ""
	for i, x := range xs {
		h := sha256.New()
		h.Write([]byte(x))
		if i > 1 {
			h.Write([]byte{0, byte(i)})
		}
		b := h.Sum(nil)
		n += int(b[0]) + len(b)
		out += string(b[:1])
	}
	return out, n
}

func HashLoop(xs []string) byte {
	h := sha256.New()
	for _, x := range xs {
		if x == "a" {
			h.Reset()
			continue
		}
		h.Write([]byte(x))
	}
	return h.Sum(nil)[31]
}

func ArrayReads(x [4]byte, n int) (s int) {
	for i := 0; i < n && i < 9; i++ {
		s += int(x[i])
	}
	return s
}

func ArrayResult(x [4]byte, n int) [4]byte {
	for i := 0; i < n && i < 9; i++ {
		if int(x[1]) == i {
			return [4]byte{}
		}
	}
	return x
}

func ArrayEqual(xs []string, x [32]byte) (n int) {
	for _, s := range xs {
		if sha256.Sum256([]byte(s)) == x {
			n++
		}
	}
	return n
}

func ArraysDiffer(a, b [3]int16) (bool, bool) { return a == b, a != b }

func SumLoop(xs []string) (b byte) {
	for _, x := range xs {
		s := sha256.Sum256([]byte(x))
		b ^= s[1] + s[len(x)]
	}
	return b
}

// The code goes on with a list that it handed over, because a call failed.
func Kept(s store, xs []int) (n int) {
	var batch []int
	for _, x := range xs {
		batch = append(batch, x)
		if len(batch) >= 2 {
			if s.Save(batch) != nil {
				continue
			}
			batch = nil
		}
	}
	return n + len(batch) + first(batch)
}

func KeptOne(s store, xs []int) (n int) {
	var batch []int
	for _, x := range xs {
		batch = append(batch, x)
		if s.Save(batch) != nil {
			continue
		}
		batch = nil
	}
	return first(batch)
}

func first(xs []int) int {
	if len(xs) == 0 {
		return -1
	}
	return xs[0]
}
