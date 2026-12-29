package desks

type outer struct {
	Sub item
	N   int
	By  map[string]item
	Two [2]item
	Ptr []*item
}

func (t *item) up()       { t.Val++ }
func (t item) get() int   { return t.Val * 2 }
func (d *desk) bump()     { d.List[0].Val++ }
func (d *desk) put(x int) { d.List = append(d.List, item{Val: x}) }
func (d *desk) sum() int  { return items(d.List) }
func grow(p *int)         { *p += 3 }
func V1(x int) (int, int) {
	n := x
	v := desk{List: []item{{Val: n}, {Val: 2}}}
	v.List[0].up()
	return n, items(v.List)
}
func V2(x int) (int, int) {
	n := x
	v := desk{List: []item{{Val: n}, {Val: 2}}}
	grow(&v.List[0].Val)
	return n, items(v.List)
}
func V3(x int) (int, int) {
	n := x
	v := desk{List: []item{{Val: n}, {Val: 2}}}
	v.List[0] = item{Val: 7}
	return n, items(v.List)
}
func V4(x int) (int, int) {
	n := x
	v := desk{List: []item{{Val: n}, {Val: 2}}}
	v.bump()
	return n, v.sum()
}
func V5(x int) (int, int) {
	n := x
	v := &desk{List: []item{{Val: n}, {Val: 2}}}
	v.List[0].Val++
	return n, v.sum()
}
func V6(x int) (int, int) {
	n := x
	v := &desk{List: []item{{Val: n}}}
	v.put(n)
	v.put(3)
	v.List[1].Val++
	return n, v.sum()
}
func V7(x int) (int, int) {
	n := x
	v := desk{List: []item{{Val: n}, {Val: 2}}}
	for v.List[0].Val = range 3 {
		n += v.List[1].Val
	}
	return n, items(v.List)
}
func V8(x int) (int, int) { n := x; v := outer{Sub: item{Val: n}}; v.Sub.Val++; return n, v.Sub.Val }
func V9(x int) (int, int) { n := x; v := outer{Sub: item{Val: n}}; v.Sub.up(); return n, v.Sub.get() }
func X1(x int) (int, int) {
	n := x
	v := outer{Two: [2]item{{Val: n}, {Val: 2}}}
	v.Two[0].Val++
	return n, v.Two[0].Val + items(v.Two[:])
}
func X2(x int) (int, int) {
	n := x
	v := outer{By: map[string]item{"a": {Val: n}}}
	t := v.By["a"]
	t.Val++
	v.By["a"] = t
	return n, v.By["a"].Val
}
func X3(x int) (int, int) {
	n := x
	v := outer{Ptr: []*item{{Val: n}}}
	v.Ptr[0].Val++
	return n, v.Ptr[0].Val
}
func X4(x int) (int, int) {
	n := x
	v := desk{List: []item{{Val: n}, {Val: 2}}}
	p := &v.List[0]
	p.Val++
	return n, items(v.List)
}
func X5(x int) (int, int) {
	n := x
	v := desk{List: []item{{Val: n}, {Val: 2}}}
	w := v
	w.List[0].Val++
	return n, items(v.List)
}
func X6(x int) (int, int) {
	n := x
	v := desk{List: []item{{Val: n}, {Val: 2}}}
	(v.List[0]).Val, n = 5, 6
	return n, items(v.List)
}
func X7(x int) (int, int) {
	n := x
	v := outer{Sub: item{Val: n}}
	t := v.Sub
	t.Val++
	return n, v.Sub.Val
}
func X8(x int) (int, int) {
	n := x
	v := outer{Sub: item{Val: n}}
	t := &v.Sub
	t.Val++
	return n, v.Sub.Val
}
func X9(x int) (int, int) {
	n := x
	v := &desk{List: []item{{Val: n}, {Val: 2}}}
	v.put(4)
	s := v.List
	s[0].Val += 9
	return n, v.sum()
}
func Y1(x int) (int, int) {
	n := x
	v := &desk{List: []item{{Val: n}, {Val: 2}}}
	v.put(4)
	return n, v.sum()
}
