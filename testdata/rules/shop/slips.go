package shop

import "errors"

// Packing slips: a loop that cuts pieces out of a slip, and loops that call one another.

var ErrSlipCut = errors.New("slip is cut off")

// SlipNote reads the note at off. Its first byte is its length. A bar in it keeps the
// byte after it as it is, so the note has no such bar.
func SlipNote(slip []byte, off int) (note []byte, end int, err error) {
	if off < 0 || off >= len(slip) {
		return nil, off, ErrSlipCut
	}
	size := int(slip[off])
	off++
	if off+size > len(slip) {
		return nil, off, ErrSlipCut
	}
	kept := 0
	for i := 0; i < size; i++ {
		if slip[off+i] != '|' {
			continue
		}
		if i+1 >= size {
			return nil, off + i, ErrSlipCut
		}
		note = append(note, slip[off+kept:off+i]...)
		i++
		kept = i
	}
	return append(note, slip[off+kept:off+size]...), off + size, nil
}

// nextItem finds the item after the one at from. A semicolon in quotes is part of
// an item, and one at the end of the line starts none.
func nextItem(line string, from int) (int, bool) {
	for i := from; i < len(line)-1; i++ {
		if line[i] == ';' {
			return i + 1, false
		}
		if line[i] == '"' {
			i++
			for i < len(line)-1 && line[i] != '"' {
				i++
			}
		}
	}
	return len(line), true
}

func CountItems(line string) int {
	n := 1
	at, last := nextItem(line, 0)
	for !last {
		n++
		at, last = nextItem(line, at)
	}
	return n
}

func ItemStarts(line string) []int {
	starts := []int{0}
	at, last := nextItem(line, 0)
	for !last {
		starts = append(starts, at)
		at, last = nextItem(line, at)
	}
	return starts
}
