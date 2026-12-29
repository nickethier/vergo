// Package logrecords reads log records with variable-length numbers.
package logrecords

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
)

var (
	ErrOverflow = errors.New("record: number too long")
	ErrNegative = errors.New("record: negative length")
	ErrTrailing = errors.New("record: bytes after the record")
)

type byteReader interface {
	io.Reader
	io.ByteReader
}

type single struct{ r io.Reader }

func (s single) Read(p []byte) (int, error) { return s.r.Read(p) }

func (s single) ReadByte() (byte, error) {
	var b [1]byte
	_, err := io.ReadFull(s.r, b[:])
	return b[0], err
}

func asByteReader(r io.Reader) byteReader {
	if br, ok := r.(byteReader); ok {
		return br
	}
	return single{r}
}

func readUvarint(r io.ByteReader) (uint32, error) {
	var v uint32
	for i := 0; i < 5; i++ {
		b, err := r.ReadByte()
		if err != nil {
			return 0, err
		}
		v |= uint32(b&0x7f) << (7 * i)
		if b < 0x80 {
			return v, nil
		}
	}
	return 0, ErrOverflow
}

func readVarint(r io.ByteReader) (int32, error) {
	u, err := readUvarint(r)
	if err != nil {
		return 0, err
	}
	return int32(u>>1) ^ -int32(u&1), nil
}

func readBytes(r byteReader) ([]byte, error) {
	n, err := readVarint(r)
	if err != nil {
		return nil, err
	}
	if n == -1 {
		return nil, nil
	}
	if n < 0 {
		return nil, ErrNegative
	}
	b := make([]byte, n)
	if _, err := io.ReadFull(r, b); err != nil {
		return nil, fmt.Errorf("record: %d bytes: %w", n, err)
	}
	return b, nil
}

type Record struct {
	Attributes byte
	TimeDelta  int32
	Offset     int32
	Key        []byte
	Value      []byte
	Partition  int16
}

func Read(in io.Reader) (Record, error) {
	r := asByteReader(in)
	var rec Record
	var err error
	if rec.Attributes, err = r.ReadByte(); err != nil {
		return rec, err
	}
	if rec.TimeDelta, err = readVarint(r); err != nil {
		return rec, err
	}
	if rec.Offset, err = readVarint(r); err != nil {
		return rec, err
	}
	if rec.Key, err = readBytes(r); err != nil {
		return rec, err
	}
	if rec.Value, err = readBytes(r); err != nil {
		return rec, err
	}
	err = binary.Read(r, binary.BigEndian, &rec.Partition)
	return rec, err
}

func Parse(data []byte) (Record, error) {
	r := bytes.NewReader(data)
	rec, err := Read(r)
	if err != nil {
		return Record{}, err
	}
	if r.Len() != 0 {
		return Record{}, ErrTrailing
	}
	return rec, nil
}

func RuleShortRecord(data []byte) bool {
	_, err := Parse(data)
	return len(data) >= 7 || err != nil
}

func RuleFirstByte(data []byte) bool {
	rec, err := Parse(data)
	return err != nil || rec.Attributes == data[0]
}

func RuleKeyFits(data []byte) bool {
	rec, err := Parse(data)
	return err != nil || len(rec.Key) < len(data)
}
