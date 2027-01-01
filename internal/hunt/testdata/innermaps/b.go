package innermaps

func reset(t *T) { t.M = map[string]map[string]int{"a": {}} }

func (t *T) wipe() { clear(t.M) }

func (t *T) refill() {
	clear(t.M)
	t.M["a"] = map[string]int{}
}

func (t *T) count() { t.N++ }

func (t *T) add(a, b string) {
	row := t.M[a]
	if row == nil {
		row = map[string]int{}
		t.M[a] = row
	}
	row[b]++
}

func J1(n int) int {
	m := map[int]map[int]int{1: {}}
	row := m[1]
	delete(m, 1)
	m[1] = map[int]int{}
	row[1] = n
	return len(m[1])
}

func J2(n int) int {
	m := map[int]map[int]int{}
	row := m[1]
	m[1] = map[int]int{}
	clear(m)
	return c(row == nil) + len(m)
}

func J3(n int) int {
	m := map[int]map[int]int{1: {}}
	row := m[1]
	clear(m)
	m[1] = map[int]int{}
	clear(m)
	m[1] = map[int]int{2: 2}
	row[1] = n
	return len(m[1]) + 10*len(row)
}

func J4(xs []int) int {
	m := map[int]map[int]int{}
	r := 0
	for _, x := range xs {
		m[0] = map[int]int{}
		row := m[0]
		clear(m)
		m[0] = map[int]int{}
		row[x] = 1
		r += len(m[0])
	}
	return r
}

func J5(n int) int {
	v := &T{M: map[string]map[string]int{"a": {}}}
	row := v.M["a"]
	v.M = map[string]map[string]int{"a": {}}
	row["q"] = n
	return len(v.M["a"])
}

func J6(n int) int {
	m := map[int]map[int]int{}
	a := map[int]int{}
	m[1] = a
	clear(m)
	m[1] = map[int]int{}
	a[3] = n
	return len(m[1])
}

func J7(n int) int {
	m := map[int]map[int]int{}
	a := map[int]int{}
	m[1] = a
	a[3] = n
	clear(m)
	return len(a)
}

func J8(n int) int {
	t := T{}
	reset(&t)
	row := t.M["a"]
	reset(&t)
	row["z"] = n
	return len(t.M["a"])
}

func J9(t T, n int) int {
	t.M = map[string]map[string]int{"a": {}}
	row := t.M["a"]
	t.M = map[string]map[string]int{"a": {}}
	row["z"] = n
	return len(t.M["a"])
}

func J10(n int) int {
	m := map[int]map[int]int{1: {}}
	row, ok := m[1]
	clear(m)
	m[1] = map[int]int{}
	if ok {
		row[5] = n
	}
	return len(m[1])
}

func J11(n int) int {
	m := map[int]map[int]int{1: {}}
	row := m[1]
	if n > 0 {
		clear(m)
		m[1] = map[int]int{}
	}
	delete(row, 1)
	row[1]++
	return len(m[1])
}

func J12(n int) int {
	m := map[int]map[int]int{1: {1: n}}
	row := m[1]
	clear(m)
	m[1] = map[int]int{1: n}
	delete(row, 1)
	return len(m[1])
}

func J13(n int) int {
	m := map[int]map[int]int{1: {1: n}}
	row := m[1]
	clear(m)
	m[1] = map[int]int{1: n}
	clear(row)
	return len(m[1])
}

func H1(n int) int {
	t := &T{M: map[string]map[string]int{"a": {}}}
	row := t.M["a"]
	t.wipe()
	t.M["a"] = map[string]int{}
	row["x"] = n
	return len(t.M["a"])
}
func H2(n int) int {
	t := &T{M: map[string]map[string]int{"a": {}}}
	row := t.M["a"]
	t.refill()
	row["x"] = n
	return len(t.M["a"])
}
func H3(n int) int {
	t := T{M: map[string]map[string]int{"a": {}}}
	row := t.M["a"]
	t = T{M: map[string]map[string]int{"a": {}}}
	row["x"] = n
	return len(t.M["a"])
}
func H4(n int) int {
	t := T{M: map[string]map[string]int{"a": {}}}
	row := t.M["a"]
	func() { t.M = map[string]map[string]int{"a": {}} }()
	row["x"] = n
	return len(t.M["a"])
}
func H5(n int) int {
	t := T{M: map[string]map[string]int{"a": {}}}
	row := t.M["a"]
	t.N = n
	row["x"] = n
	return len(t.M["a"]) + t.N
}
func H6(n int) int {
	t := &T{M: map[string]map[string]int{"a": {}}}
	row := t.M["a"]
	t.count()
	row["x"] = n
	return len(t.M["a"]) + t.N
}
func H7(n int) int {
	t := &T{M: map[string]map[string]int{}}
	t.add("a", "b")
	t.add("a", "b")
	t.wipe()
	t.add("a", "b")
	return t.M["a"]["b"]*10 + len(t.M)
}
func H8(n int) int {
	m := map[string]map[string]int{"a": {}}
	k := map[string]map[string]int{"a": {}}
	row := m["a"]
	clear(k)
	k["a"] = map[string]int{}
	row["x"] = n
	return len(m["a"])*10 + len(k["a"])
}
func H9(n int) int {
	m := map[string]map[string]int{"a": {}}
	row := m["a"]
	m = map[string]map[string]int{"a": {}}
	row["x"] = n
	return len(m["a"])
}
func H10(xs []int) int {
	m := map[int]map[int]int{}
	r := 0
	for _, x := range xs {
		clear(m)
		m[1] = map[int]int{}
		row := m[1]
		row[x] = 1
		r += len(m[1])
	}
	return r
}
func H11(n int) int {
	t := T{M: map[string]map[string]int{"a": {}}}
	row := t.M["a"]
	o := t.M
	t.M = nil
	t.M = o
	row["x"] = n
	return len(t.M["a"])
}
func H12(n int) int {
	t, u := T{M: map[string]map[string]int{"a": {}}}, T{M: map[string]map[string]int{"a": {}}}
	row := t.M["a"]
	t, u = u, t
	row["x"] = n
	return len(t.M["a"])*10 + len(u.M["a"])
}
