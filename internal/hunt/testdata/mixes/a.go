// Package mixes appends to lists that are in maps and in elements of other lists,
// where one list can be in both.
package mixes

type row struct {
	N  int
	Xs []int
}

type shelf struct {
	rows []row
	by   map[string][]int
	in   map[string][]row
	n    int
}

func newShelf(a int) *shelf {
	return &shelf{rows: []row{{N: a, Xs: []int{a, 1}}, {}}, by: map[string][]int{}, in: map[string][]row{}}
}

func total(xs []int) int {
	n := len(xs)
	for _, x := range xs {
		n = n*3 + x
	}
	return n
}

func (s *shelf) low(x int)            { s.rows[0].Xs = append(s.rows[0].Xs, x) }
func (s *shelf) add(k string, x int)  { s.by[k] = append(s.by[k], x) }
func (s *shelf) sum(k string) int     { return total(s.by[k])*7 + total(s.rows[0].Xs) }
func (s *shelf) toMap(k string)       { s.by[k] = s.rows[0].Xs }
func (s *shelf) toList(k string)      { s.rows[0].Xs = s.by[k] }
func (s *shelf) grownToMap(k string)  { s.by[k] = append(s.rows[0].Xs, 50) }
func (s *shelf) grownToList(k string) { s.rows[0].Xs = append(s.by[k], 60) }

func Apart(a, b int) int {
	s := newShelf(a)
	s.low(b)
	s.add("a", b)
	s.low(a)
	s.add("a", a)
	return s.sum("a")
}

func ListToMap(a, b int) int {
	s := newShelf(a)
	s.low(b)
	s.toMap("a")
	s.low(5)
	s.add("a", 6)
	return s.sum("a")
}

func MapToList(a, b int) int {
	s := newShelf(a)
	s.add("a", a)
	s.add("a", b)
	s.add("a", 3)
	s.toList("a")
	s.low(5)
	s.add("a", 6)
	return s.sum("a")
}

func GrownToMap(a, b int) int {
	s := newShelf(a)
	s.low(b)
	s.grownToMap("a")
	s.low(5)
	return s.sum("a")
}

func GrownToList(a, b int) int {
	s := newShelf(a)
	s.add("a", a)
	s.add("a", b)
	s.add("a", 3)
	s.grownToList("a")
	s.add("a", 6)
	return s.sum("a")
}

func MapToListOnce(a, b int) int {
	s := newShelf(a)
	s.add("a", a)
	s.add("a", b)
	s.add("a", 3)
	s.toList("a")
	s.add("a", 6)
	return s.sum("a")
}

func Plain(a, b int) int {
	m := map[string][]int{}
	rs := []row{{Xs: []int{a}}}
	rs[0].Xs = append(rs[0].Xs, b)
	rs[0].Xs = append(rs[0].Xs, b)
	m["a"] = rs[0].Xs
	m["a"] = append(m["a"], 1)
	rs[0].Xs = append(rs[0].Xs, 2)
	return total(m["a"])*5 + total(rs[0].Xs)
}

func PlainBack(a, b int) int {
	m := map[string][]int{}
	m["a"] = append(m["a"], a)
	m["a"] = append(m["a"], b)
	m["a"] = append(m["a"], b)
	rs := []row{{Xs: m["a"]}}
	m["a"] = append(m["a"], 1)
	rs[0].Xs = append(rs[0].Xs, 2)
	return total(m["a"])*5 + total(rs[0].Xs)
}

func OneSlice(a, b int) int {
	xs := make([]int, 0, 9)
	xs = append(xs, a)
	m := map[string][]int{"a": xs}
	rs := []row{{Xs: xs}}
	m["a"] = append(m["a"], 1)
	rs[0].Xs = append(rs[0].Xs, b)
	return total(m["a"])*5 + total(rs[0].Xs)
}

func NoRoom(a, b int) int {
	xs := []int{a, b}
	m := map[string][]int{"a": xs}
	rs := []row{{Xs: xs}}
	m["a"] = append(m["a"], 1)
	rs[0].Xs = append(rs[0].Xs, b)
	m["a"] = append(m["a"], 7)
	return total(m["a"])*5 + total(rs[0].Xs)
}

func RowsInMap(a, b int) int {
	m := map[string][]row{"a": {{Xs: []int{a}}}}
	m["a"][0].Xs = append(m["a"][0].Xs, b)
	rs := m["a"]
	rs[0].Xs = append(rs[0].Xs, 4)
	m["a"][0].Xs = append(m["a"][0].Xs, 5)
	return total(rs[0].Xs)
}

func RowsToMap(a, b int) int {
	rs := []row{{Xs: []int{a}}}
	rs[0].Xs = append(rs[0].Xs, b)
	m := map[string][]row{}
	m["a"] = append(m["a"], rs[0])
	m["a"] = append(m["a"], row{N: b})
	rs[0].Xs = append(rs[0].Xs, 4)
	return total(m["a"][0].Xs)*9 + total(rs[0].Xs) + len(m["a"])
}

func Group(rs []row) int {
	m := map[int][]int{}
	for i, r := range rs {
		m[r.N&1] = append(m[r.N&1], i)
	}
	return total(m[0])*7 + total(m[1])
}

func GroupRows(xs []int) int {
	m := map[int][]row{}
	for i, x := range xs {
		m[x&1] = append(m[x&1], row{N: i, Xs: xs[:1]})
	}
	n := 0
	for _, r := range m[1] {
		n = n*3 + r.N + total(r.Xs)
	}
	return n
}

func LoopBoth(xs []int) int {
	s := newShelf(1)
	for _, x := range xs {
		s.low(x)
		s.add("a", x)
	}
	return s.sum("a")
}

func LoopShared(xs []int) int {
	s := newShelf(1)
	for i, x := range xs {
		s.low(x)
		if i == 2 {
			s.toMap("a")
		}
		if i > 2 {
			s.add("a", x+1)
		}
	}
	return s.sum("a")
}

func LoopSharedBack(xs []int) int {
	s := newShelf(1)
	for i, x := range xs {
		s.add("a", x)
		if i == 2 {
			s.toList("a")
		}
		if i > 2 {
			s.low(x + 1)
		}
	}
	return s.sum("a")
}

func FilterOfMap(a, b int) int {
	m := map[string][]int{}
	m["a"] = append(m["a"], a, b, 3)
	xs := m["a"]
	out := xs[:0]
	for _, x := range xs {
		if x > 2 {
			out = append(out, x)
		}
	}
	return total(out)*5 + total(m["a"])
}

func FilterBack(a, b int) int {
	m := map[string][]int{}
	m["a"] = append(m["a"], a, b, 3)
	xs := m["a"]
	out := xs[:0]
	for _, x := range xs {
		if x > 2 {
			out = append(out, x)
		}
	}
	m["a"] = out
	m["a"] = append(m["a"], 8)
	return total(m["a"])
}

func ThroughPointer(a, b int) int {
	s := newShelf(a)
	r := &s.rows[0]
	s.by["a"] = r.Xs
	r.Xs = append(r.Xs, b)
	r.Xs = append(r.Xs, b)
	s.by["b"] = r.Xs
	r.Xs = append(r.Xs, 1)
	s.add("b", 2)
	return s.sum("b") + s.sum("a")
}
