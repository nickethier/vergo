// Copyright 2009 The Go Authors. All rights reserved.
// Go's license is at https://go.dev/LICENSE.

// This file is made from fmt/format.go in Go's own library. Do not edit it.
// number_test.go makes it, and says why each change keeps what the code does.

// Package number is the part of package fmt that writes a whole number for %d,
// %4d, %04d and %-4d, in a form that Vergo can read. The differences are:
//
//   - The text is in a slice of the formatter, not behind a pointer.
//   - Room behind the end of a slice is not used. append makes room.
//   - Other verbs, a precision and the flag # are left out.
//   - The part of fmtInteger that writes the digits is a function of its own.
package number

import "unicode/utf8"

const (
	ldigits = "0123456789abcdefx"
	udigits = "0123456789ABCDEFX"
)

type fmtFlags struct {
	widPresent bool
	minus      bool
	plus       bool
	space      bool
	zero       bool
}

type fmt struct {
	buf []byte

	fmtFlags

	wid int // width
}

func (f *fmt) writePadding(n int) {
	if n <= 0 { // No padding bytes needed.
		return
	}
	// Decide which byte the padding should be filled with.
	padByte := byte(' ')
	// Zero padding is allowed only to the left.
	if f.zero && !f.minus {
		padByte = byte('0')
	}
	// Fill padding with padByte.
	padding := make([]byte, n)
	for i := range padding {
		padding[i] = padByte
	}
	f.buf = append(f.buf, padding...)
}

func (f *fmt) pad(b []byte) {
	if !f.widPresent || f.wid == 0 {
		f.buf = append(f.buf, b...)
		return
	}
	width := f.wid - utf8.RuneCount(b)
	if !f.minus {
		// left padding
		f.writePadding(width)
		f.buf = append(f.buf, b...)
	} else {
		// right padding
		f.buf = append(f.buf, b...)
		f.writePadding(width)
	}
}

func (f *fmt) fmtInteger(u uint64, isSigned bool) {
	b := number(*f, u, isSigned)

	// Left padding with zeros has already been handled like precision earlier
	// or the f.zero flag is ignored due to an explicitly set precision.
	oldZero := f.zero
	f.zero = false
	f.pad(b)
	f.zero = oldZero
}

func number(f fmt, u uint64, isSigned bool) []byte {
	negative := isSigned && int64(u) < 0
	if negative {
		u = -u
	}

	size := 68
	// The already allocated f.intbuf with a capacity of 68 bytes
	// is large enough for integer formatting when no precision or width is set.
	if f.widPresent {
		// Account 3 extra bytes for possible addition of a sign and "0x".
		width := 3 + f.wid // wid and prec are always positive.
		if width > size {
			// We're going to need a bigger boat.
			size = width
		}
	}
	buf := make([]byte, size)

	// Two ways to ask for extra leading zero digits: %.3d or %03d.
	// If both are specified the f.zero flag is ignored and
	// padding with spaces is used instead.
	prec := 0
	if f.zero && !f.minus && f.widPresent { // Zero padding is allowed only to the left.
		prec = f.wid
		if negative || f.plus || f.space {
			prec-- // leave room for sign
		}
	}

	// Because printing is easier right-to-left: format u into buf, ending at buf[i].
	// We could make things marginally faster by splitting the 32-bit case out
	// into a separate block but it's not worth the duplication, so u has 64 bits.
	i := len(buf)
	// Use constants for the division and modulo for more efficient code.
	// Switch cases ordered by popularity.
	for u >= 10 {
		i--
		next := u / 10
		buf[i] = byte('0' + u - next*10)
		u = next
	}
	i--
	buf[i] = ldigits[u]
	for i > 0 && prec > len(buf)-i {
		i--
		buf[i] = '0'
	}

	if negative {
		i--
		buf[i] = '-'
	} else if f.plus {
		i--
		buf[i] = '+'
	} else if f.space {
		i--
		buf[i] = ' '
	}
	return buf[i:]
}

// Whole returns the text that a formatter with these settings has after it writes
// u behind the text old. A signed number has its bits in u.
func Whole(old []byte, u uint64, isSigned, zero, minus, widPresent bool, wid int) []byte {
	f := fmt{buf: old, fmtFlags: fmtFlags{widPresent: widPresent, minus: minus, zero: zero}, wid: wid}
	f.fmtInteger(u, isSigned)
	return f.buf
}
