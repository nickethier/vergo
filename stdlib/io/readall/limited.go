// Made from Go's io/io.go by readall_test.go. Do not edit.

package readall

import "io"

type limitedBytes struct {
	R *bytesReader // underlying reader
	N int64        // max bytes remaining
}

func (l *limitedBytes) Read(room int) (b []byte, err error) {
	if l.N <= 0 {
		return nil, io.EOF
	}
	if int64(room) > l.N {
		room = int(l.N)
	}
	b, err = l.R.Read(room)
	l.N -= int64(len(b))
	return
}

func readAllLimitedBytes(r *limitedBytes, caps []int) ([]byte, error) {
	// Build slices of exponentially growing size,
	// then copy into a perfectly-sized slice at the end.
	b := make([]byte, 0, 512)
	capacity := 512
	// Starting with next equal to 256 (instead of say 512 or 1024)
	// allows less memory usage for small inputs that finish in the
	// early growth stages, but we grow the read sizes quickly such that
	// it does not materially impact medium or large inputs.
	next := 256
	chunks := make([]string, 0, 4)
	// Invariant: finalSize = sum(len(c) for c in chunks)
	var finalSize int
	for {
		read, err := r.Read(capacity - len(b))
		b = append(b, read...)
		if err != nil {
			if err == io.EOF {
				err = nil
			}
			if len(chunks) == 0 {
				return b, err
			}

			// Build our final right-sized slice.
			finalSize += len(b)
			final := append([]byte(nil), make([]byte, finalSize)...)[:0]
			for _, chunk := range chunks {
				final = append(final, chunk...)
			}
			final = append(final, b...)
			return final, err
		}

		if capacity-len(b) < capacity/16 {
			// Move to the next intermediate slice.
			chunks = append(chunks, string(b))
			finalSize += len(b)
			b = append([]byte(nil), make([]byte, next)...)[:0]
			capacity = next
			if block := len(chunks) - 1; block < len(caps) && caps[block] > next {
				capacity = caps[block]
			}
			next += next / 2
		}
	}
}

type limitedStrings struct {
	R *stringsReader // underlying reader
	N int64          // max bytes remaining
}

func (l *limitedStrings) Read(room int) (b []byte, err error) {
	if l.N <= 0 {
		return nil, io.EOF
	}
	if int64(room) > l.N {
		room = int(l.N)
	}
	b, err = l.R.Read(room)
	l.N -= int64(len(b))
	return
}

func readAllLimitedStrings(r *limitedStrings, caps []int) ([]byte, error) {
	// Build slices of exponentially growing size,
	// then copy into a perfectly-sized slice at the end.
	b := make([]byte, 0, 512)
	capacity := 512
	// Starting with next equal to 256 (instead of say 512 or 1024)
	// allows less memory usage for small inputs that finish in the
	// early growth stages, but we grow the read sizes quickly such that
	// it does not materially impact medium or large inputs.
	next := 256
	chunks := make([]string, 0, 4)
	// Invariant: finalSize = sum(len(c) for c in chunks)
	var finalSize int
	for {
		read, err := r.Read(capacity - len(b))
		b = append(b, read...)
		if err != nil {
			if err == io.EOF {
				err = nil
			}
			if len(chunks) == 0 {
				return b, err
			}

			// Build our final right-sized slice.
			finalSize += len(b)
			final := append([]byte(nil), make([]byte, finalSize)...)[:0]
			for _, chunk := range chunks {
				final = append(final, chunk...)
			}
			final = append(final, b...)
			return final, err
		}

		if capacity-len(b) < capacity/16 {
			// Move to the next intermediate slice.
			chunks = append(chunks, string(b))
			finalSize += len(b)
			b = append([]byte(nil), make([]byte, next)...)[:0]
			capacity = next
			if block := len(chunks) - 1; block < len(caps) && caps[block] > next {
				capacity = caps[block]
			}
			next += next / 2
		}
	}
}
