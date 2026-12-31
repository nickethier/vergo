// Package chunks reads a file of chunks: a name, a length and a body.
package chunks

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
)

var (
	ErrSignature = errors.New("chunk: bad signature")
	ErrOrder     = errors.New("chunk: body before head")
	ErrSize      = errors.New("chunk: wrong size")
)

const signature = "\x89IMG"

type Image struct {
	Width, Height uint32
	Depth         uint8
	Color         uint8
	Comment       string
	Body          []byte
	Chunks        int
	Closed        bool
}

type chunk struct {
	name uint32
	data []byte
}

const (
	nameHead = 0x48454144
	nameText = 0x54455854
	nameBody = 0x424f4459
	nameDone = 0x444f4e45
)

func readChunk(r io.Reader) (chunk, error) {
	var size, name uint32
	if err := binary.Read(r, binary.BigEndian, &size); err != nil {
		return chunk{}, err
	}
	if err := binary.Read(r, binary.BigEndian, &name); err != nil {
		return chunk{}, fmt.Errorf("chunk name: %w", err)
	}
	data, err := io.ReadAll(io.LimitReader(r, int64(size)))
	if err != nil {
		return chunk{}, err
	}
	if uint32(len(data)) != size {
		return chunk{}, io.ErrUnexpectedEOF
	}
	return chunk{name: name, data: data}, nil
}

func (m *Image) head(data []byte) error {
	if len(data) != 10 {
		return ErrSize
	}
	m.Width = binary.BigEndian.Uint32(data[0:4])
	m.Height = binary.BigEndian.Uint32(data[4:8])
	m.Depth, m.Color = data[8], data[9]
	return nil
}

func Decode(r io.Reader) (*Image, error) {
	sig := make([]byte, len(signature))
	if _, err := io.ReadFull(r, sig); err != nil {
		return nil, err
	}
	if string(sig) != signature {
		return nil, ErrSignature
	}
	m := &Image{}
	for !m.Closed {
		c, err := readChunk(r)
		if err != nil {
			return nil, err
		}
		m.Chunks++
		switch c.name {
		case nameHead:
			if err := m.head(c.data); err != nil {
				return nil, err
			}
		case nameText:
			m.Comment = string(c.data)
		case nameBody:
			if m.Width == 0 {
				return nil, ErrOrder
			}
			m.Body = append(m.Body, c.data...)
		case nameDone:
			m.Closed = true
		}
	}
	return m, nil
}

func Parse(data []byte) (*Image, error) { return Decode(bytes.NewReader(data)) }

func RuleClosed(data []byte) bool {
	m, err := Parse(data)
	return err != nil || m.Closed
}

func RuleBodyHasWidth(data []byte) bool {
	m, err := Parse(data)
	return err != nil || len(m.Body) == 0 || m.Width != 0
}

func RuleSignature(data []byte) bool {
	_, err := Parse(data)
	return len(data) >= 4 && string(data[:4]) == signature || err != nil
}
