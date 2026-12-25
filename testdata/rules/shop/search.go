package shop

import (
	"errors"
	"strings"
	"unicode/utf8"
)

const maxNote = 200

var ErrBadNote = errors.New("the note is too long or not valid text")

// CheckNote accepts a note that a customer adds to an order.
func CheckNote(note string) error {
	if len(note) > maxNote || !utf8.ValidString(note) {
		return ErrBadNote
	}
	return nil
}

// Option is something a customer can add to an item, such as gift wrap.
type Option struct {
	Name  string
	Cents int
}

func FindOption(options []Option, name string) (Option, bool) {
	for _, o := range options {
		if o.Name == name {
			return o, true
		}
	}
	return Option{}, false
}

// ReceiptLine splits a name that is too long for a line of the receipt, at a
// space if it can.
func ReceiptLine(name string, width int) (line, rest string) {
	if width <= 0 || len(name) <= width {
		return name, ""
	}
	cut := strings.LastIndex(name[:width], " ")
	if cut <= 0 {
		cut = width
	}
	return name[:cut], name[cut:]
}
