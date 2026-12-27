// Package windowloops has functions that write a slice in three or more loops.
package windowloops

// Rows has a loop in a loop in a loop, and leaves two of them early.
func Rows(xs []uint64, w int) {
	for i := 0; i < len(xs); i += w + 1 {
		for j := i; j < len(xs); j++ {
			if xs[j] == 0 {
				break
			}
			for k := i; k < j; k++ {
				if xs[k] > xs[j] {
					xs[k], xs[j] = xs[j], xs[k]
					continue
				}
				xs[k]++
			}
		}
	}
}

// Sides has loops on both sides of a branch, so none of them comes first.
func Sides(xs []uint64, a, b int) {
	if a < b {
		for i := a; i < b; i++ {
			xs[i] += 2
		}
	} else {
		for i := b; i < a; i++ {
			xs[i] *= 3
		}
	}
	for i, j := 0, len(xs)-1; i < j; i, j = i+1, j-1 {
		xs[i], xs[j] = xs[j], xs[i]
	}
}

// Carried keeps five numbers from loop to loop. Two come from elements that
// later stores change.
func Carried(xs []uint64, a, b int) {
	first, last := int(xs[a]&7), int(xs[b]&7)
	i, j, steps := a, b, 0
	for i < j {
		xs[i] = xs[j]
		i++
		steps++
	}
	for steps < first && j > a {
		xs[j-1] += uint64(steps + i)
		j--
		steps++
	}
	for k := 0; k < last+steps && k < len(xs); k++ {
		xs[k] ^= uint64(first + i - j)
	}
}

// Five loops, of which the last can go outside the slice.
func Five(xs []uint64, a, b int) {
	for i := a; i < b; i++ {
		xs[i]++
	}
	for i := b; i > a; i-- {
		xs[i-1] += xs[a]
	}
	for i := a; i < b; i++ {
		for j := i; j < b; j++ {
			xs[i] ^= xs[j]
		}
	}
	for i := 0; i <= b; i++ {
		xs[i] += 5
	}
}

// Halves calls itself between three loops and at the end.
func Halves(xs []uint64, a, b, d int) {
	for i := a; i < b; i++ {
		xs[i] += uint64(d)
	}
	m := a + (b-a)/2
	for i := a; i < m; i++ {
		xs[i] ^= 1
	}
	if a < m && m < b {
		Halves(xs, a, m, d+1)
		for i := m; i < b; i++ {
			xs[i] *= 3
		}
		Halves(xs, m, b, d+2)
	} else {
		for i := a; i < b; i++ {
			xs[i]++
		}
		for i := b; i > a; i-- {
			xs[i-1] *= 5
		}
	}
}

// KeptElement needs an element after stores in another loop.
func KeptElement(xs []uint64, a, b int) {
	x := xs[a]
	for i := a; i < b; i++ {
		xs[i]++
	}
	for i := a; i < b; i++ {
		xs[i] += x
	}
	for i := a; i < b; i++ {
		xs[i] ^= x
	}
}

// KeptAddress keeps the address of an element.
func KeptAddress(xs []uint64, a, b int) {
	p := &xs[a]
	for i := a; i < b; i++ {
		xs[i]++
	}
	for i := a; i < b; i++ {
		*p += uint64(i)
	}
	for i := a; i < b; i++ {
		xs[i]--
	}
}

// Shorter works on a part of its slice.
func Shorter(xs []uint64, a, b int) {
	for i := a; i < b; i++ {
		xs[i]++
	}
	ys := xs[1:]
	for i := a; i < b; i++ {
		ys[i]++
	}
	for i := a; i < b; i++ {
		xs[i]--
	}
}

// Replaced continues with another slice.
func Replaced(xs []uint64, a, b int) {
	for i := a; i < b; i++ {
		xs[i]++
	}
	for i := a; i < b; i++ {
		xs = append(xs, 1)
	}
	for i := a; i < b; i++ {
		xs[i]--
	}
}

// PartCall calls itself for a part of its slice.
func PartCall(xs []uint64, a, b int) {
	for i := a; i < b; i++ {
		xs[i]++
	}
	for i := a; i < b; i++ {
		xs[i] ^= 1
	}
	for i := a; i < b; i++ {
		xs[i]--
	}
	if a < b {
		PartCall(xs[1:], a, b-1)
	}
}

// Jumps has a cycle with two ways in, besides three loops.
func Jumps(xs []uint64, a, b int) {
	for i := a; i < b; i++ {
		xs[i]++
	}
	for i := a; i < b; i++ {
		xs[i] ^= 1
	}
	for i := a; i < b; i++ {
		xs[i]--
	}
	k := a
	if a > 1 {
		goto second
	}
first:
	xs[k]++
	k++
second:
	xs[k] += 2
	if k < b {
		goto first
	}
}

// Nine has one loop more than the layout has room for.
func Nine(xs []uint64, a, b int) {
	for i := a; i < b; i++ {
		xs[i]++
	}
	for i := a; i < b; i++ {
		xs[i]++
	}
	for i := a; i < b; i++ {
		xs[i]++
	}
	for i := a; i < b; i++ {
		xs[i]++
	}
	for i := a; i < b; i++ {
		xs[i]++
	}
	for i := a; i < b; i++ {
		xs[i]++
	}
	for i := a; i < b; i++ {
		xs[i]++
	}
	for i := a; i < b; i++ {
		xs[i]++
	}
	for i := a; i < b; i++ {
		xs[i]++
	}
}
