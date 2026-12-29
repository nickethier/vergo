package shop

// Cup is a cup in a rack.
type Cup struct {
	Color string
	Size  int
}

// CupRack holds the clean cups.
type CupRack struct{ Cups []Cup }

// Put adds a cup.
func (r *CupRack) Put(c Cup) { r.Cups = append(r.Cups, c) }

// Slots says how many cups the given shelves hold, with 12 on each.
func Slots(shelves []string) int { return 12 * len(shelves) }
