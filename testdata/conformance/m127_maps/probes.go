package stocks

// Ledger has maps whose elements are maps, lists and interfaces.
type Ledger struct {
	rows  map[string]map[string]int
	lists map[string][]int
	last  map[string]any
	moves int
}

func NewLedger(places ...string) *Ledger {
	l := &Ledger{rows: map[string]map[string]int{}, lists: map[string][]int{}, last: map[string]any{}}
	for _, p := range places {
		l.rows[p] = map[string]int{}
	}
	return l
}

func (l *Ledger) Add(place, item string, n int) {
	row, ok := l.rows[place]
	if !ok {
		row = map[string]int{}
		l.rows[place] = row
	}
	row[item] += n
	l.lists[item] = append(l.lists[item], n)
	l.moves++
}

func (l *Ledger) Drop(place, item string) int {
	row := l.rows[place]
	delete(row, item)
	return len(row)
}

// Stock adds twice, to one place or to two.
func Stock(same bool, n int) (int, int) {
	l, other := NewLedger("a"), "a"
	if !same {
		other = "b"
	}
	l.Add("a", "x", n)
	l.Add(other, "x", 1)
	return l.rows["a"]["x"], len(l.rows)
}

// Dropped takes the only item out of a row, which stays in the map.
func Dropped(place string, n int) (int, int, bool) {
	l := NewLedger()
	l.Add("a", "x", n)
	left := l.Drop(place, "x")
	_, there := l.rows["a"]
	return left, l.rows["a"]["x"], there
}

// History keeps the numbers in order.
func History(k string, n int) (int, int) {
	l := NewLedger()
	l.Add("a", "x", n)
	l.Add("b", "x", n+1)
	l.Add("a", k, n+2)
	xs := l.lists["x"]
	return len(xs), xs[len(xs)-1]
}

// Kind stores a number or a text.
func Kind(text bool, n int) int {
	l := NewLedger()
	l.last["x"] = n
	if text {
		l.last["x"] = "word"
	}
	switch v := l.last["x"].(type) {
	case int:
		return v
	case string:
		return -len(v)
	}
	return 0
}

// Unmade writes to a row that nobody made.
func Unmade(made bool) int {
	l := NewLedger()
	if made {
		l.rows["a"] = map[string]int{}
	}
	l.rows["a"]["x"] = 1
	return len(l.rows["a"])
}
