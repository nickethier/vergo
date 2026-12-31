// Package decoding has a decoder that keeps its first error, as many binary
// protocols do.
package decoding

import (
	"bytes"
	"encoding/binary"
	"errors"
	"io"
)

var (
	ErrLimit = errors.New("decoder: length over the limit")
	ErrBool  = errors.New("decoder: bad bool")
)

type Decoder struct {
	r     io.Reader
	order binary.ByteOrder
	buf   [8]byte
	limit uint32
	read  int64
	err   error
}

func NewDecoder(r io.Reader, limit uint32) *Decoder {
	return &Decoder{r: r, order: binary.LittleEndian, limit: limit}
}

func (d *Decoder) fill(n int) []byte {
	if d.err != nil {
		return nil
	}
	m, err := io.ReadFull(d.r, d.buf[:n])
	d.read += int64(m)
	if err != nil {
		d.err = err
		return nil
	}
	return d.buf[:n]
}

func (d *Decoder) Uint8() uint8 {
	if b := d.fill(1); b != nil {
		return b[0]
	}
	return 0
}

func (d *Decoder) Uint16() uint16 {
	if b := d.fill(2); b != nil {
		return d.order.Uint16(b)
	}
	return 0
}

func (d *Decoder) Uint32() uint32 {
	if b := d.fill(4); b != nil {
		return d.order.Uint32(b)
	}
	return 0
}

func (d *Decoder) Bool() bool {
	switch d.Uint8() {
	case 0:
		return false
	case 1:
		return true
	}
	if d.err == nil {
		d.err = ErrBool
	}
	return false
}

func (d *Decoder) Bytes() []byte {
	n := d.Uint32()
	if d.err != nil {
		return nil
	}
	if n > d.limit {
		d.err = ErrLimit
		return nil
	}
	b := make([]byte, n)
	m, err := io.ReadFull(d.r, b)
	d.read += int64(m)
	if err != nil {
		d.err = err
		return nil
	}
	return b
}

func (d *Decoder) String() string { return string(d.Bytes()) }

type Account struct {
	ID      uint32
	Region  uint16
	Active  bool
	Name    string
	Key     []byte
	Version uint8
}

func Decode(data []byte) (Account, error) {
	d := NewDecoder(bytes.NewReader(data), 64)
	a := Account{
		ID:     d.Uint32(),
		Region: d.Uint16(),
		Active: d.Bool(),
		Name:   d.String(),
		Key:    d.Bytes(),
	}
	a.Version = d.Uint8()
	if d.err != nil {
		return Account{}, d.err
	}
	return a, nil
}

func RuleNameLimit(data []byte) bool {
	a, err := Decode(data)
	return err != nil || len(a.Name) <= 64
}

func RuleShortAccount(data []byte) bool {
	_, err := Decode(data)
	return len(data) >= 16 || err != nil
}
