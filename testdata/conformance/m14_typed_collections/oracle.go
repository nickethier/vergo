package collections

// These extra targets extend the differential matrix without coupling the
// width and parallel-assignment cases to the frozen capability proofs.
func UInt32At(xs []uint32, i int) uint32 { return xs[i] }

func UInt64At(xs []uint64, i int) uint64 { return xs[i] }

func Swap(a [4]uint16, i int) ([4]uint16, [4]uint16) {
	b := a
	b[i], b[1] = b[1], b[i]
	return a, b
}
