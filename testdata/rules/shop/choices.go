package shop

// Urgency is how soon support answers a ticket.
type Urgency int

func (u Urgency) Label() string {
	switch {
	case u < 0:
		return "low"
	case u < 5:
		return "normal"
	case u < 9:
		return "high"
	}
	return "critical"
}

// Queue returns the support queue for a label, or -1.
func Queue(label string) int {
	switch label {
	case "low":
		return 0
	case "normal":
		return 1
	case "high":
		return 2
	case "critical":
		return 3
	}
	return -1
}

// tierRates holds the points per euro of each loyalty tier.
var tierRates = map[int]float32{0: 1, 1: 1.25, 2: 1.5, 3: 2, 4: 5}

func TierRate(tier int) float32 { return tierRates[tier] }

// Bin is a place in the store room, ordered by aisle, then by code.
type Bin struct{ Aisle, Code string }

func (s Bin) Compare(o Bin) int {
	if s.Aisle != o.Aisle {
		if s.Aisle < o.Aisle {
			return -1
		}
		return 1
	}
	if s.Code < o.Code {
		return -1
	}
	if s.Code > o.Code {
		return 1
	}
	return 0
}

// ReadField returns width bits of a packed scanner record, starting at bit at.
func ReadField(words []uint64, at, width uint64) (uint64, bool) {
	size := uint64(len(words)) * 64
	if width > 64 || at > size || width > size-at {
		return 0, false
	}
	if width == 0 {
		return 0, true
	}
	i, off := at>>6, at&63
	v := words[i] >> off
	if off+width > 64 {
		v |= words[i+1] << (64 - off)
	}
	if width < 64 {
		v &= 1<<width - 1
	}
	return v, true
}
