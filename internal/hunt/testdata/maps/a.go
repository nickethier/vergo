// Package maps reads maps through a second name near calls that write them, in
// an order that Go does fix.
package maps

type B struct{ M map[string]int }

func (b *B) put(k string, v int) int { b.M[k] = v; return v }
func (b *B) use(v, w int) int        { return b.put("a", v) + w }

func Argument(x int) int { b := B{M: map[string]int{"a": 1}}; m := b.M; return b.put("c", m["a"]) + x }
func Earlier(x int) int {
	b := B{M: map[string]int{"a": 1}}
	m := b.M
	v, ok := m["a"]
	w := b.put("a", x)
	if ok {
		return v
	}
	return w
}
func Condition(x int) int {
	b := B{M: map[string]int{"a": 1}}
	m := b.M
	if m["a"] == 1 && b.put("a", x) == 3 {
		return 1
	}
	return b.use(1, 2)
}
func Later(x int) int {
	b := B{M: map[string]int{"a": 1}}
	m := b.M
	b.put("a", x)
	return m["a"]
}
