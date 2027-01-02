package main

import "testing"

const sharedReaderSource = `package pay

import (
	"bytes"
	"encoding/binary"
)

func kind(r *bytes.Reader) (byte, error) { return r.ReadByte() }

func pair(r *bytes.Reader) (uint16, error) {
	var n uint16
	err := binary.Read(r, binary.BigEndian, &n)
	return n, err
}

func Header(data []byte) (uint16, int, bool) {
	r := bytes.NewReader(data)
	_, _ = kind(r)
	n, err := pair(r)
	return n, r.Len(), err == nil
}
`

func TestSharedReaderRules(t *testing.T) {
	t.Run("success", func(t *testing.T) {
		proveRules(t, sharedReaderSource, `package pay

func RuleHeader(a, b, c, d byte) bool {
	n, left, ok := Header([]byte{a, b, c, d})
	return ok && left == 1 && n == uint16(b)<<8 | uint16(c)
}
`, 1)
	})
	t.Run("mutated consumption", func(t *testing.T) {
		proveRules(t, sharedReaderSource, `package pay

func RuleFalseHeader(a, b, c, d byte) bool {
	_, left, _ := Header([]byte{a, b, c, d})
	return left == 2
}
`, 1)
	})
}
