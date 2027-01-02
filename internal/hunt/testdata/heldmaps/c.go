package heldmaps

// These use the map in and after loops.

func D1(v shop, xs []int) int {
	m := v.Stock
	t := 0
	for _, x := range xs {
		t += x
	}
	if m == nil {
		return t
	}
	return -t
}
func D2(v shop, xs []int) int {
	t := 0
	for _, x := range xs {
		if v.Stock == nil {
			t += x
		}
	}
	return t
}
func D3(v shop, xs []int) int {
	m := v.Stock
	t := 0
	for _, x := range xs {
		if m == nil {
			t += x
		}
	}
	return t
}
func D4(n int, xs []int) int {
	v := shop{}
	if n > 2 {
		v.Stock = map[string]int{}
	}
	t := 0
	for _, x := range xs {
		if v.Stock == nil {
			t += x
		}
	}
	return t
}
func D5(n int, xs []int) int {
	v := shop{}
	if n > 2 {
		v.Stock = map[string]int{}
	}
	m := v.Stock
	t := 0
	for _, x := range xs {
		if m == nil {
			t += x
		}
	}
	return t
}
func D6(v *shop, xs []int) int {
	if v == nil {
		return 0
	}
	m := v.Stock
	t := 0
	for _, x := range xs {
		t += x
	}
	if m == nil {
		return t
	}
	return -t
}
func D7(v *shop, a, b int) int {
	if v == nil {
		return 0
	}
	m := v.Stock
	if a > 3 {
		a = 3
	}
	if b > 3 {
		b = 3
	}
	if a > b {
		a, b = b, a
	}
	if m == nil {
		return a
	}
	return b + len(m)
}
func D8(n, a, b int) int {
	v := shop{}
	if n > 1 {
		v.Stock = map[string]int{"a": 1}
	}
	m := v.Stock
	if a > 3 {
		a = 3
	}
	if b > 3 {
		b = 3
	}
	if a > b {
		a, b = b, a
	}
	if m == nil {
		return a
	}
	return b + len(m)
}
func (s *shop) has(k string) bool {
	m := s.Stock
	if m == nil {
		return false
	}
	_, ok := m[k]
	return ok
}
func D9(n int, k string) bool {
	v := shop{}
	if n > 1 {
		v.Stock = map[string]int{"a": 1}
	}
	return v.has(k)
}
