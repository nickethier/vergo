package desks

func Ranged(x int) (int, int) {
	n := x
	v := desk{List: []item{{Val: n}, {Val: 2}}}
	for i := range v.List {
		v.List[i].Val += i + 1
	}
	return n, items(v.List)
}

func RangedCopy(x int) (int, int) {
	n := x
	v := desk{List: []item{{Val: n}, {Val: 2}}}
	for _, t := range v.List {
		t.Val++
		n += t.Val
	}
	return n, items(v.List)
}

func RangedPointer(x int) (int, int) {
	n := x
	v := &desk{List: []item{{Val: n}, {Val: 2}}}
	for i := range v.List {
		t := &v.List[i]
		t.Val += 4
	}
	return n, v.sum()
}

func Swapped(x int) (int, int) {
	n := x
	v := desk{List: []item{{Val: n}, {Val: 2}}}
	v.List[0], v.List[1] = v.List[1], v.List[0]
	v.List[1].Val++
	return n, items(v.List)
}

func Called(x int) (int, int) {
	n := x
	v := desk{List: []item{{Val: n, Run: func(a int) int { return a + n }}, {Val: 2}}}
	v.List[0].Val++
	return n, v.List[0].Run(v.List[0].Val)
}

func Replaced(x int) (int, int) {
	n := x
	v := desk{List: []item{{Val: n, Run: half}, {Val: 2}}}
	v.List[0].Run = func(a int) int { return a * 3 }
	v.List[0].Val--
	return n, v.List[0].Run(v.List[0].Val)
}

func half(x int) int { return x / 2 }

func newDesk(n int) *desk {
	d := &desk{List: []item{{Val: n, Run: half}}}
	d.put(n)
	return d
}

func Made(x int) (int, int) {
	n := x
	v := newDesk(n)
	v.bump()
	v.List[1].Val += 2
	return n, v.sum() + v.List[0].Run(9)
}

type room struct {
	D    desk
	Desk []desk
}

func Deep(x int) (int, int) {
	n := x
	v := room{D: desk{List: []item{{Val: n}, {Val: 2}}}}
	v.D.List[0].Val++
	return n, items(v.D.List)
}

func Deeper(x int) (int, int) {
	n := x
	v := room{Desk: []desk{{List: []item{{Val: n}, {Val: 2}}}}}
	v.Desk[0].List[0].Val++
	return n, items(v.Desk[0].List)
}

var fixed = desk{List: []item{{Val: 1, Run: half}, {Val: 2}}}

func Fixed(x int) int { return items(fixed.List) + fixed.List[0].Run(x) }

func Branch(x int) (int, int) {
	n := x
	v := desk{List: []item{{Val: n}}}
	if x > 3 {
		v.List = append(v.List, item{Val: n})
		v.List[1].Val++
	}
	return n, items(v.List)
}
