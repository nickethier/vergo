package schedules

import "errors"

// The functions here call a function that changes a local struct inside of a
// larger expression.

type shape interface{ area(n int) int }

type square struct{ side int }

func (s *square) area(n int) int { return s.side*s.side + n }

type line struct{ len int }

func (l line) area(n int) int { return l.len - n }

type sheet struct {
	shape
	n    int
	tags []int
	back shape
	log  func(string)
}

func (s *sheet) cut(n int) int {
	s.back = s.shape
	s.shape = &square{side: n}
	s.n += n
	s.tags = append(s.tags, n)
	return s.n
}

func (s *sheet) fold(n int) error {
	if n < 0 {
		return errors.New("negative")
	}
	if s.shape == nil {
		s.shape = line{len: n}
		return nil
	}
	s.shape = line{len: s.shape.area(n)}
	return nil
}

func (s sheet) total() int { return s.n*3 + len(s.tags) }

func C1(n, m int) int {
	s := &sheet{n: 1}
	if s.fold(n) != nil || s.fold(m) != nil {
		return s.n
	}
	return s.area(2)
}

func C2(n, m int) int {
	s := &sheet{n: 1}
	if s.fold(n) == nil && s.cut(m) > 3 {
		return s.area(2)
	}
	return s.n
}

func C3(n int) int {
	s := &sheet{n: 1}
	return s.cut(n) + s.area(1)
}

func C4(n int) int {
	s := &sheet{n: 1}
	return s.total() + s.cut(n)
}

func C5(n int) int {
	s := sheet{n: 1}
	x := s
	return x.total() + s.cut(n) + x.n
}

func C6(n int) int {
	s := &sheet{n: 1}
	xs := []int{s.n, s.cut(n), s.n}
	return xs[0]*100 + xs[1]*10 + xs[2]
}

func add3(a, b, c int) int { return a*9 + b*3 + c }

func C7(n int) int {
	s := &sheet{n: 1}
	return add3(2, s.cut(n), 7) + 1
}

func C8(n int) int {
	s := &sheet{n: 1}
	return add3(n/2, s.cut(n), 7/n)
}

func C9(n int) int {
	s := &sheet{n: 1}
	switch s.cut(n) {
	case 1:
		return s.area(1)
	case 3:
		return -s.area(2)
	}
	return s.n
}

func C10(n int) int {
	s := &sheet{n: 1}
	for s.cut(1) < n&7 {
		s.n++
	}
	return s.area(s.n)
}

func C11(n int) int {
	s := &sheet{n: 1}
	for i := 0; i < n&3; i++ {
		if s.cut(i) > 4 {
			break
		}
	}
	if s.shape == nil {
		return -1
	}
	return s.area(s.n)
}

func C12(n int) int {
	s := &sheet{n: 1}
	if x := s.cut(n); x > 2 {
		return s.area(x)
	} else if y := s.cut(x); y > 1 {
		return s.back.area(y)
	}
	return s.n
}

func C13(n int) int {
	s := &sheet{n: 1}
	if n > 2 {
		return s.n
	} else if s.cut(n) > 1 {
		return s.back.area(n)
	}
	return s.area(4)
}

func C14(n int) int {
	s := &sheet{n: 1}
	t := s
	t.n = 5
	if s.cut(n) > t.n {
		return -1
	}
	return t.area(s.n)
}

func C15(n int) int {
	s := &sheet{n: 1}
	s.cut(n)
	t := *s
	if t.cut(2) > 5 {
		return s.area(1)*10 + t.back.area(1)
	}
	return s.area(1)*10 - t.area(1)
}

func C16(n int) int {
	s := &sheet{n: 1}
	if s.fold(n) != nil {
		s = &sheet{shape: line{len: 3}}
	}
	return s.area(1)
}

func C17(n int, xs []int) int {
	s := &sheet{tags: xs}
	if s.cut(n) == 2 && len(xs) > 0 {
		return xs[0]
	}
	return len(s.tags)
}

func C18(n int, xs []int) int {
	if len(xs) == 0 {
		return 0
	}
	s := &sheet{tags: xs[:len(xs)-1]}
	if s.cut(n) == 2 {
		return s.area(1)
	}
	return xs[len(xs)-1]
}

func (s *sheet) grow(n int) (out int) {
	defer func() { s.n = 9 }()
	s.shape = line{len: n}
	return s.n
}

func C19(n int) int {
	s := &sheet{n: 1}
	if s.grow(n) == 1 {
		return s.area(s.n)
	}
	return 0
}

func (s *sheet) deep(n int) int {
	if n <= 0 {
		return 0
	}
	s.shape = line{len: n}
	return s.deep(n-1) + 1
}

func C20(n int) int {
	s := &sheet{n: 1}
	if s.deep(n&3) == 1 {
		return s.area(s.n)
	}
	return s.n
}

// lose changes only its own copy of the pointer after the first line.
func lose(s *sheet, n int) bool {
	s.shape = line{len: n}
	s = &sheet{}
	s.shape = line{len: 0}
	return s.n == 0
}

func C21(n int) int {
	s := &sheet{n: 1}
	if lose(s, n) {
		return s.area(1)
	}
	return 0
}

func early(s *sheet, n int) int {
	for i := range 4 {
		if i == n {
			s.shape = &square{side: i}
			return i
		}
		s.shape = line{len: i}
	}
	return -1
}

func C22(n int) int {
	s := &sheet{n: 1}
	if early(s, n) > 1 {
		return s.area(1)
	}
	return -s.area(2)
}

func two(a, b *sheet) bool {
	a.shape = line{len: 4}
	b.shape = &square{side: 2}
	return a.shape == nil
}

func C23(n int) int {
	a, b := &sheet{}, &sheet{}
	if two(a, b) {
		return 0
	}
	return a.area(n)*7 + b.area(n)
}

func C24(n int) int {
	a := &sheet{}
	if two(a, a) {
		return 0
	}
	return a.area(n)
}

func C25(n int) int {
	s := &sheet{shape: &square{side: n}}
	q := s.shape.(*square)
	if s.cut(3) > 1 {
		return q.side*10 + s.area(1)
	}
	return q.side
}

func C26(n int) int {
	s := &sheet{shape: &square{side: n}}
	q := s.shape.(*square)
	q.side = 4
	if s.fold(1) != nil {
		return 2
	}
	return s.area(1)
}

func C27(n int) int {
	q := square{side: n}
	s := &sheet{shape: &q}
	if s.cut(2) > n {
		q.side = 7
	}
	return s.back.area(1)
}

func C28(n int) int {
	s := &sheet{}
	if s.fold(n&7) != nil {
		return 0
	}
	t := *s
	if t.fold(2) != nil {
		return 1
	}
	return s.area(1)*20 + t.area(1)
}

func C29(n int) int {
	s := &sheet{n: n}
	ok := s.fold(n) == nil
	if !ok {
		return 1
	}
	var f shape = s
	return f.area(1)
}

func C30(n int) int {
	var s sheet
	if err := s.fold(n); err != nil {
		return s.area(1)
	}
	return s.area(1)
}
