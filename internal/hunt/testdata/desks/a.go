// Package desks changes elements of lists of structs that have functions, where the
// list is in a field of another struct.
package desks

type item struct {
	Key string
	Val int
	Run func(int) int
}
type plain struct {
	Key string
	Val int
}
type desk struct{ List []item }
type pdesk struct{ List []plain }

func items(ts []item) (n int) {
	for _, t := range ts {
		n = n*2 + t.Val
	}
	return n
}

func W1(x int) (int, int) {
	n := x
	v := desk{List: []item{{Val: n}, {Val: 2}}}
	v.List[0].Val++
	return n, items(v.List)
}
func W2(x int) (int, int) {
	n := x
	v := desk{List: []item{{Val: n}, {Val: 2}}}
	v.List[0].Val++
	return n, v.List[0].Val
}
func W3(x int) (int, int) {
	n := x
	v := []item{{Val: n}, {Val: 2}}
	v[0].Val++
	return n, items(v)
}
func W4(x int) (int, int) {
	n := x
	v := pdesk{List: []plain{{Val: n}, {Val: 2}}}
	v.List[0].Val++
	return n, v.List[0].Val
}
func W5(x int) (int, int) {
	n := x
	v := item{Val: n}
	v.Val++
	return n, v.Val
}
func W6(x int) (int, int) {
	n := x
	v := desk{List: []item{{Val: n}, {Val: 2}}}
	w := v.List
	w[0].Val += 5
	return n, v.List[0].Val
}
func W7(x int) (int, int) {
	n := x
	v := map[string]item{"a": {Val: n}}
	t := v["a"]
	t.Val++
	return n, t.Val
}
