package places

// Forked appends to one list in two rows. The second append can overwrite what
// the first one added.
func Forked(vals []int, a, b int) int {
	rows := []row{{vals: vals}, {vals: vals}}
	rows[0].vals = append(rows[0].vals, a)
	rows[1].vals = append(rows[1].vals, b)
	return rows[0].vals[len(vals)]
}

// Stale reads the input after a filter has overwritten it.
func Stale(xs []int) int {
	n := len(Kept(xs))
	for _, x := range xs {
		n = n*10 + x
	}
	return n
}

// Ahead writes an element before the loop reads it.
func Ahead(xs []int) []int {
	out := xs[:0]
	for _, x := range xs {
		out = append(out, x, x)
	}
	return out
}

// Lost appends to the list of a row, but the row does not get the result.
func Lost(rows []row, v int) []int {
	n := 0
	for i := range rows {
		n += len(append(rows[i].vals, v))
	}
	return append(rows[0].vals, n)
}

// Inner writes to an element of a list in a row.
func Inner(v int) int {
	rows := []row{{vals: []int{1, 2}}}
	rows[0].vals[1] = v
	return rows[0].vals[1]
}
