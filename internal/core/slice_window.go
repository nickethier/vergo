package core

// A view is a snapshot of one logical backing object. Go's slice descriptor
// carries its visible length and remaining capacity. The origin and absolute
// offset survive narrower reslices. Only the storage ABI exposes them.
type sliceWindow struct {
	cells          []uint64
	origin, offset uint64
}

func storageViewOf(v Value) sliceWindow {
	return sliceWindow{v.Slice, v.Word, v.Fields[0].Word}
}

func (w sliceWindow) value() Value {
	return Value{Word: w.origin, Slice: w.cells, Fields: []Value{{Word: w.offset}}}
}

func (w sliceWindow) sub(lo, hi, max uint64) (sliceWindow, error) {
	if lo > hi || hi > max || max > uint64(cap(w.cells)) {
		return sliceWindow{}, ErrBounds
	}
	w.cells = w.cells[lo:hi:max]
	w.offset += lo
	return w, nil
}

func (w sliceWindow) read(i uint64) (uint64, error) {
	if i >= uint64(len(w.cells)) {
		return 0, ErrBounds
	}
	return w.cells[i], nil
}

// Never mutate the snapshot from which overlapping sources, earlier reads
// and suspended calls still obtain their values. Keep spare cells observable.
func (w sliceWindow) fork() sliceWindow {
	if w.cells != nil {
		z := make([]uint64, len(w.cells), cap(w.cells))
		copy(z[:cap(z)], w.cells[:cap(w.cells)])
		w.cells = z
	}
	return w
}

func (w sliceWindow) store(i, v uint64) (sliceWindow, error) {
	if i >= uint64(len(w.cells)) {
		return sliceWindow{}, ErrBounds
	}
	w = w.fork()
	w.cells[i] = v
	return w, nil
}

// Typed collection inputs expose only the visible sequence. Do not read or
// allocate the unmodelled capacity of an arbitrary caller's backing slice.
func sequence(s []uint64) sliceWindow { return sliceWindow{cells: s[:len(s):len(s)]} }
