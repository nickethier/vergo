// Package innermaps takes a map out of another map, which then gets new entries
// that are equal to the old ones. The map that the code took is not in it any more.
package innermaps

type T struct {
	M map[string]map[string]int
	N int
}

func c(b bool) int {
	if b {
		return 1
	}
	return 0
}

func c2(a, b bool) int { return c(a)*2 + c(b) }

func I1(n int) int {
	m := map[string]map[string]int{"a": {"x": n}}
	row := m["a"]
	clear(m)
	m["a"] = map[string]int{"x": n}
	row["x"] = 77
	return m["a"]["x"]
}

func I2(n int) int {
	v := T{M: map[string]map[string]int{"a": {"x": n}}}
	row := v.M["a"]
	v.M = map[string]map[string]int{"a": {"x": n}}
	row["x"] = 77
	return v.M["a"]["x"]
}

func I3(n int) int {
	v := T{M: map[string]map[string]int{"a": {"x": n}}}
	row := v.M["a"]
	clear(v.M)
	v.M["a"] = map[string]int{"x": n}
	row["x"] = 77
	return v.M["a"]["x"]
}

func I4(n int) int {
	v := T{M: map[string]map[string]int{"a": nil}}
	row := v.M["a"]
	v.M["a"] = map[string]int{}
	return c2(row == nil, v.M["a"] == nil)
}

func I5(n int) int {
	v := T{M: map[string]map[string]int{}}
	row := v.M["a"]
	v.M["a"] = map[string]int{"x": n}
	return c2(row == nil, v.M["a"] == nil)
}

func I6(n int) int {
	m := map[string]map[string]int{"a": {"x": n}}
	row := m["a"]
	delete(m, "a")
	m["a"] = map[string]int{"x": n}
	row["x"] = 77
	return m["a"]["x"]
}

func I7(n int) int {
	m := map[string]map[string]int{"a": {"x": n}, "b": {}}
	row := m["a"]
	m["b"]["x"] = 3
	delete(m, "a")
	return len(row)*10 + len(m) + c(m["a"] == nil)*100
}

func I8(xs []int) int {
	t := T{M: map[string]map[string]int{}}
	r := 0
	for _, x := range xs {
		row := t.M["a"]
		if row == nil {
			row = map[string]int{}
			t.M["a"] = row
			r += 100
		}
		row["x"] += x
	}
	return r + t.M["a"]["x"]
}

func I9(t T, n int) int {
	row := t.M["a"]
	t.M = map[string]map[string]int{"a": {"x": n}}
	return c2(row == nil, t.M["a"] == nil)
}

func I10(t T) int {
	row := t.M["a"]
	t.M = nil
	return c2(row == nil, t.M["a"] == nil) + 4*len(row)
}

func I11(n int) int {
	m := map[string]map[string]int{"a": {"x": n}}
	row := m["a"]
	m["a"] = map[string]int{"x": n}
	row["x"] = 77
	return m["a"]["x"]
}

func I12(n int) int {
	m := map[string]map[string]int{"a": {}}
	row := m["a"]
	clear(m)
	m["a"] = map[string]int{}
	row["x"] = 77
	return len(m["a"])
}

func I13(n int) int {
	m := map[string]map[string]int{"a": {}}
	row := m["a"]
	clear(m)
	m["a"] = map[string]int{}
	m["a"]["x"] = n
	return len(row)
}

func I14(n int) int {
	m := map[string]map[string]int{"a": {}}
	row := m["b"]
	clear(m)
	m["a"] = map[string]int{}
	return c(row == nil) + len(m)*2
}
