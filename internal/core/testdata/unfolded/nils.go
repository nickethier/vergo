package unfolded

var limit9 int

type nilErr struct{ n int }

func (*nilErr) Error() string { return "e" }

type chain9 struct {
	v    int
	next *chain9
}

func NilErrorOfPointer(n int) bool {
	var err error = (*nilErr)(nil)
	var p *nilErr
	if n > 3 {
		err = nil
	}
	return err == p
}

func NoPlaceOfRange(n int) int {
	i, m := n, map[int]*nilErr{}
	for i, m[i] = range []*nilErr{{1}, {2}} {
	}
	return len(m) + i
}

func NoPackagePlace(n int) int {
	limit9 = 0
	xs := []int{0, 0}
	limit9, xs[limit9] = 1, n
	return xs[0]
}

func NoZeroSign(n int) float64 {
	x, y := 5.0, -5.0
	z := x + y
	if n > 3 {
		return 1 / (z * y)
	}
	small := -1e-60
	return 1 / float64(float32(small))
}

func ZeroSignOfSum(n int) (float64, int) {
	x := float64(n)
	y := x - x
	return 1 / -y, n
}
