package stocks

import "maps"

// SharedRow puts one row under two keys.
func SharedRow(n int) int {
	l := NewLedger("a")
	l.rows["b"] = l.rows["a"]
	l.rows["a"]["x"] = n
	return l.rows["b"]["x"]
}

// Copied has a copy of the outer map, with the same rows.
func Copied(n int) int {
	l := NewLedger("a")
	rows := maps.Clone(l.rows)
	l.rows["a"]["x"] = n
	return rows["a"]["x"]
}

// Kept changes an element of a list that the map holds.
func Kept(n int) int {
	l := NewLedger()
	l.Add("a", "x", 1)
	xs := l.lists["x"]
	xs[0] = n
	return l.lists["x"][0]
}

// Forked appends twice to one list.
func Forked(n int) int {
	l := NewLedger()
	l.lists["x"] = append(l.lists["x"], 1, 2, 3, 4, 5)
	one := append(l.lists["x"], n)
	l.lists["x"] = append(l.lists["x"], n+1)
	return one[5]
}
