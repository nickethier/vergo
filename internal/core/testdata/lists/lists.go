// Package lists reads slices of strings, Booleans and structs.
package lists

type Size struct{ W, H uint8 }

type Item struct {
	Name  string
	Cents int32
	Qty   uint16
	Size  Size
	Tags  [2]uint8
	Notes []uint8
	Gone  bool
	Rate  complex128 // no model
}

type Names []string

func Contains(names []string, name string) bool {
	for _, x := range names {
		if x == name {
			return true
		}
	}
	return false
}

// First panics when names is empty.
func First(names Names) int { return len(names[0]) }

func ByteAt(names []string, i, j int) uint8 { return names[i][j] }

func AnySet(set []bool) bool {
	for i := range set {
		if set[i] {
			return true
		}
	}
	return false
}

// Total copies each element into a local variable.
func Total(items []Item) int32 {
	var t int32
	for _, it := range items {
		if it.Gone {
			continue
		}
		t += it.Cents * int32(int16(it.Qty>>1))
	}
	return t
}

// Area reads fields through the address of an element.
func Area(items []Item) uint8 {
	var a uint8
	for i := 0; i < len(items); i++ {
		a += items[i].Size.W * items[i].Size.H
	}
	return a
}

func Tag(items []Item, i, j int) uint8 { return items[i].Tags[j] }

func Note(items []Item, i, j int) uint8 { return items[i].Notes[j] }

func Named(items []Item, name string) int {
	for i := range items {
		if items[i].Name == name {
			return i
		}
	}
	return -1
}

// Fresh declares a variable inside the loop, which is zero on every pass.
func Fresh(items []Item) uint8 {
	var n uint8
	for i := range items {
		var s Size
		if items[i].Gone {
			s.W = 1
		}
		n = n*2 + s.W
	}
	return n
}

// Shared takes several slices at once.
func Shared(items []Item, names []string, set []bool) bool {
	for i, it := range items {
		if i < len(names) && i < len(set) && set[i] && names[i] == it.Name {
			return true
		}
	}
	return false
}

func FirstNamed(items []Item) bool {
	return len(items) == 0 || Named(items, items[0].Name) == 0
}
