// Package shelf has functions that search or combine lists of structs in a
// loop, and that return a struct or a pointer to one.
package shelf

import "errors"

type Item struct {
	ID     int64
	Price  int64
	Name   string
	labels map[string]string
}

var ErrMissing = errors.New("no such item")

// Find returns the first item with an ID.
func Find(items []*Item, id int64) *Item {
	for _, it := range items {
		if it.ID == id {
			return it
		}
	}
	return nil
}

// Lookup skips items that are nil.
func Lookup(items []*Item, id int64) (*Item, bool) {
	for _, it := range items {
		if it != nil && it.ID == id {
			return it, true
		}
	}
	return nil, false
}

type Tag struct{ Weight, Order int64 }

// Heaviest returns the first tag with the most weight.
func Heaviest(tags []Tag) (Tag, bool) {
	if len(tags) == 0 {
		return Tag{}, false
	}
	best := tags[0]
	for _, t := range tags[1:] {
		if t.Weight > best.Weight {
			best = t
		}
	}
	return best, true
}

// Cheapest keeps a pointer that it got from the list.
func Cheapest(items []*Item) *Item {
	var best *Item
	for _, it := range items {
		if best == nil || it.Price < best.Price {
			best = it
		}
	}
	return best
}

// Latest keeps the address of its loop variable. Each pass has a new one.
func Latest(tags []Tag) *Tag {
	var last *Tag
	for _, t := range tags {
		if last == nil || t.Order >= last.Order {
			last = &t
		}
	}
	return last
}

// Element keeps the address of an element of the list.
func Element(tags []Tag, order int64) *Tag {
	for i := range tags {
		if tags[i].Order == order {
			return &tags[i]
		}
	}
	return nil
}

// Lightest keeps the address of a field of an element.
func Lightest(tags []Tag) *int64 {
	var best *int64
	for i := range tags {
		if best == nil || tags[i].Weight < *best {
			best = &tags[i].Weight
		}
	}
	return best
}

// Raised changes the struct before the pass ends, so last points to the change.
func Raised(tags []Tag) *Tag {
	var last *Tag
	for _, t := range tags {
		last = &t
		t.Weight++
	}
	return last
}

// Smallest keeps a pointer to a number.
func Smallest(ps []*int64) *int64 {
	var best *int64
	for _, p := range ps {
		if p != nil && (best == nil || *p < *best) {
			best = p
		}
	}
	return best
}

// Combined keeps a struct that it replaces on each pass.
func Combined(tags []Tag) Tag {
	var sum Tag
	for _, t := range tags {
		sum = Tag{Weight: sum.Weight + t.Weight, Order: max(sum.Order, t.Order)}
	}
	return sum
}

type Shelf struct {
	items []*Item
	limit int64
}

// Get returns an error for an ID that is not on the shelf.
func (s *Shelf) Get(id int64) (*Item, error) {
	for _, it := range s.items {
		if it.ID == id {
			return it, nil
		}
	}
	return nil, ErrMissing
}

func (s *Shelf) Has(id int64) bool {
	_, err := s.Get(id)
	return err == nil
}

func (s *Shelf) All() []*Item { return s.items }

// Below copies the pointers of a list.
func (s *Shelf) Below() []*Item {
	var out []*Item
	for _, it := range s.items {
		if it.Price < s.limit {
			out = append(out, it)
		}
	}
	return out
}

// PriceOf uses the result of a loop.
func PriceOf(items []*Item, id int64) int64 {
	it := Find(items, id)
	if it == nil {
		return -1
	}
	return it.Price
}

// Dearer uses the result of one loop in another one.
func Dearer(items []*Item) int64 {
	low := Cheapest(items)
	var n int64
	for _, it := range items {
		if it.Price > low.Price {
			n++
		}
	}
	return n
}

// The functions below are outside the model.

// Reused has one variable for all passes, as every loop had before Go 1.22.
func Reused(tags []Tag) *Tag {
	var t Tag
	var first *Tag
	for i := range tags {
		t = tags[i]
		if first == nil {
			first = &t
		}
	}
	return first
}

func Raise(items []*Item, id int64) *Item {
	for _, it := range items {
		if it.ID == id {
			it.Price++
			return it
		}
	}
	return nil
}

type Node struct {
	Value int64
	Next  *Node
}

func End(n *Node) *Node {
	for n != nil && n.Next != nil {
		n = n.Next
	}
	return n
}

// Overwritten changes the element that first points to.
func Overwritten(tags []Tag) int64 {
	first := Element(tags, 1)
	kept := append(tags[:0], Tag{Weight: 7})
	if first == nil {
		return int64(len(kept))
	}
	return first.Weight
}

// Emptied changes an element after its address was kept.
func Emptied(n int64) *Tag {
	tags := make([]Tag, 1)
	first := &tags[0]
	tags[0].Weight = n
	return first
}
