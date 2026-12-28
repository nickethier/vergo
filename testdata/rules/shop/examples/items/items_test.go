package items

import ()

type Item interface {
	ID() string
	Raw() []byte
}

func FirstRawLen(items []Item) int {
	for _, it := range items {
		if b := it.Raw(); len(b) > 0 {
			return len(b)
		}
	}
	return 0
}

type fakeItem struct {
	id  string
	raw []byte
}

func (f fakeItem) ID() string  { return f.id }
func (f fakeItem) Raw() []byte { return f.raw }
func RuleFirstRawLenNonNegative(b []byte) bool {
	return FirstRawLen([]Item{fakeItem{id: "a", raw: b}}) >= 0
}
