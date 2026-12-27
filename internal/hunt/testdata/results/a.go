package p

import "errors"

type c struct{ n, m int }

func mk(n int) *c         { return &c{n, 1} }
func (x *c) next() int    { x.n++; return x.n }
func (x *c) get() int     { return x.n }
func val(n int) c         { return c{n, 2} }
func two(n int) (*c, int) { return &c{n, 3}, n * 2 }
func try(n int) (*c, error) {
	if n%5 == 4 {
		return nil, errors.New("x")
	}
	return &c{n, 3}, nil
}
func pair(n int) (*c, *c)       { return &c{n, 3}, &c{n * 2, 4} }
func list(n int) []int          { return []int{n, n + 1} }
func dict(n int) map[string]int { return map[string]int{"a": n} }
func lists(n int) ([]int, int)  { return []int{n, n + 1}, n }
func text(n int) string         { return string(rune('a' + n%5&3)) }
func arr(n int) [2]int          { return [2]int{n, n + 1} }
func boxed(n int) any           { return n }
func fail(n int) error {
	if n%2 == 0 {
		return errors.New("x")
	}
	return nil
}
func fn(n int) func(int) int { return func(x int) int { return x + n } }

type big struct {
	xs []int
	m  map[string]int
	in c
}

func mkBig(n int) *big        { return &big{xs: []int{n}, m: map[string]int{"a": n}, in: c{n, 5}} }
func (b *big) push(x int) int { b.xs = append(b.xs, x); return len(b.xs) }
func (b *big) put(x int) int  { b.m["b"] = x; return len(b.m) }

func sum(xs []int) (s int) {
	for _, x := range xs {
		s += x
	}
	return s
}

func After(xs []int) int {
	s := sum(xs)
	d := mk(s % 100)
	for range 2 {
		s += d.next()
	}
	return s
}
func AfterRead(xs []int) int {
	s := sum(xs)
	s %= 100
	for _, x := range xs {
		s = (s + x) % 100
	}
	d := mk(s)
	for range 2 {
		s += d.get()
	}
	return s
}
func AfterField(xs []int) int {
	s := 0
	for _, x := range xs {
		s = (s + x) % 100
	}
	d := mk(s)
	for range 2 {
		s += d.n * d.m
	}
	return s
}
func AfterNext(xs []int) int {
	s := 0
	for _, x := range xs {
		s = (s + x) % 100
	}
	d := mk(s)
	for range 2 {
		s += d.next()
	}
	return s + d.n
}
func AfterVal(xs []int) int {
	s := 0
	for _, x := range xs {
		s = (s + x) % 100
	}
	d := val(s)
	for range 2 {
		s += d.next()
	}
	return s + d.n
}
func AfterTwo(xs []int) int {
	s := 0
	for _, x := range xs {
		s = (s + x) % 100
	}
	d, k := two(s)
	for range 2 {
		s += d.next() + k
	}
	return s + d.n
}
func AfterTry(xs []int) int {
	s := 0
	for _, x := range xs {
		s = (s + x) % 100
	}
	d, err := try(s)
	if err != nil {
		return -1
	}
	for range 2 {
		s += d.next()
	}
	return s + d.n
}
func AfterPair(xs []int) int {
	s := 0
	for _, x := range xs {
		s = (s + x) % 100
	}
	d, e := pair(s)
	for range 2 {
		s += d.next() - e.next()*3
	}
	return s + d.n
}
func AfterList(xs []int) int {
	s := 0
	for _, x := range xs {
		s = (s + x) % 100
	}
	d := list(s)
	for i := range d {
		s += d[i]
	}
	return s + len(d)
}
func AfterStore(xs []int) int {
	s := 0
	for _, x := range xs {
		s = (s + x) % 100
	}
	d := list(s)
	for i := range 2 {
		d[i] += s
		s += d[i]
	}
	return s + d[0]
}
func AfterApp(xs []int) int {
	s := 0
	for _, x := range xs {
		s = (s + x) % 100
	}
	d := list(s)
	for i := range 3 {
		d = append(d, i+s)
	}
	return sum(d)
}
func AfterLists(xs []int) int {
	s := 0
	for _, x := range xs {
		s = (s + x) % 100
	}
	d, k := lists(s)
	for i := range d {
		s += d[i] * k
	}
	return s
}
func AfterDict(xs []int) int {
	s := 0
	for _, x := range xs {
		s = (s + x) % 100
	}
	d := dict(s)
	for range 2 {
		s += d["a"]
	}
	return s
}
func AfterDictW(xs []int) int {
	s := 0
	for _, x := range xs {
		s = (s + x) % 100
	}
	d := dict(s)
	for range 2 {
		d["a"]++
		s += d["a"]
	}
	return s + len(d)
}
func AfterText(xs []int) int {
	s := 0
	for _, x := range xs {
		s = (s + x) % 100
	}
	d := text(s)
	for range 2 {
		s += int(d[0])
	}
	return s
}
func AfterArr(xs []int) int {
	s := 0
	for _, x := range xs {
		s = (s + x) % 100
	}
	d := arr(s)
	for i := range 2 {
		s += d[i]
	}
	return s
}
func AfterAny(xs []int) int {
	s := 0
	for _, x := range xs {
		s = (s + x) % 100
	}
	d := boxed(s)
	for range 2 {
		if v, ok := d.(int); ok {
			s += v
		}
	}
	return s
}
func AfterErr(xs []int) int {
	s := 0
	for _, x := range xs {
		s = (s + x) % 100
	}
	d := fail(s)
	for range 2 {
		if d != nil {
			s += 7
		}
	}
	return s
}
func AfterFn(xs []int) int {
	s := 0
	for _, x := range xs {
		s = (s + x) % 100
	}
	d := fn(s)
	for range 2 {
		s = d(s)
	}
	return s
}
func AfterPush(xs []int) int {
	s := 0
	for _, x := range xs {
		s = (s + x) % 100
	}
	d := mkBig(s)
	for i := range 2 {
		s += d.push(i) + d.xs[0]
	}
	return s + d.in.n
}
func AfterPut(xs []int) int {
	s := 0
	for _, x := range xs {
		s = (s + x) % 100
	}
	d := mkBig(s)
	for i := range 2 {
		s += d.put(i) + d.m["a"]
	}
	return s
}

func InRead(xs []int) int {
	s := 0
	for _, x := range xs {
		d := mk(x % 100)
		s += d.n
		for range 2 {
			s += d.get()
		}
	}
	return s
}
func InOnce(xs []int) int {
	s := 0
	for _, x := range xs {
		d := mk(x % 100)
		s += d.next()
	}
	return s
}
func InTwo(xs []int) int {
	s := 0
	for _, x := range xs {
		d, k := two(x % 100)
		for range 2 {
			s += d.next() * k
		}
	}
	return s
}
func InTry(xs []int) int {
	s := 0
	for _, x := range xs {
		d, err := try(x % 100)
		if err != nil {
			continue
		}
		for range 2 {
			s += d.next()
		}
	}
	return s
}
func InPair(xs []int) int {
	s := 0
	for _, x := range xs {
		d, e := pair(x % 100)
		for range 2 {
			s += d.next() - 3*e.next()
		}
	}
	return s
}
func InList(xs []int) int {
	s := 0
	for _, x := range xs {
		d := list(x % 100)
		for i := range 2 {
			d[i]++
			s = s*3 + d[i]
		}
	}
	return s
}
func InDict(xs []int) int {
	s := 0
	for _, x := range xs {
		d := dict(x % 100)
		for range 2 {
			d["a"]++
			s = s*3 + d["a"]
		}
	}
	return s
}
func InBig(xs []int) int {
	s := 0
	for _, x := range xs {
		d := mkBig(x % 100)
		for i := range 2 {
			s = s*3 + d.push(i) + d.xs[0]
		}
	}
	return s
}
func InPut(xs []int) int {
	s := 0
	for _, x := range xs {
		d := mkBig(x % 100)
		for i := range 2 {
			s = s*3 + d.put(i) + d.m["a"]
		}
	}
	return s
}
func InAgain(xs []int) int {
	s := 0
	d := mk(5)
	for _, x := range xs {
		for range 2 {
			s += d.next()
		}
		d = mk(x % 100)
	}
	return s + d.n
}
func InCond(xs []int) int {
	s := 0
	for _, x := range xs {
		d := mk(x % 100)
		if x > 5 {
			d = mk(3)
		}
		for range 2 {
			s += d.next()
		}
	}
	return s
}
func InPtr(xs []int) int {
	s := 0
	for _, x := range xs {
		d := mk(x % 100)
		p := &d.m
		for range 2 {
			*p++
			s += d.next() * d.m
		}
	}
	return s
}
func Lit(xs []int) int {
	s := 0
	for _, x := range xs {
		d := &c{x % 100, 1}
		for range 2 {
			s += d.next()
		}
	}
	return s
}
func New(xs []int) int {
	s := 0
	for _, x := range xs {
		d := new(c)
		d.n = x % 100
		for range 2 {
			s += d.next()
		}
	}
	return s
}
func BigIn(xs []int) int {
	s := 0
	for _, x := range xs {
		d := mkBig(x % 100)
		for range 2 {
			s += d.in.next()
		}
	}
	return s
}
