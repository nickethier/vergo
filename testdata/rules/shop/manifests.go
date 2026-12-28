package shop

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
)

// Couriers send a manifest as a file: a header, a note, and one weight for each
// parcel.

var ErrManifest = errors.New("not a manifest")

type ManifestHeader struct {
	Version  uint8
	Express  bool
	NoteSize uint16
}

type Manifest struct {
	Header  ManifestHeader
	Note    []byte
	Parcels int
	Heavy   int
	Rest    int
}

// readWeight reads one weight in grams.
func readWeight(r io.Reader) (uint32, error) {
	var b [4]byte
	if _, err := io.ReadFull(r, b[:]); err != nil {
		return 0, fmt.Errorf("weight: %w", err)
	}
	return binary.BigEndian.Uint32(b[:]), nil
}

// ParseHeader reads the four bytes that start a manifest.
func ParseHeader(data []byte) (ManifestHeader, error) {
	var h ManifestHeader
	if err := binary.Read(bytes.NewReader(data), binary.BigEndian, &h); err != nil {
		return ManifestHeader{}, fmt.Errorf("header: %w", err)
	}
	if h.Version == 0 {
		return ManifestHeader{}, ErrManifest
	}
	return h, nil
}

// ReadNote returns the text after the header, at most limit bytes of it.
func ReadNote(data []byte, limit uint8) ([]byte, error) {
	return io.ReadAll(io.LimitReader(bytes.NewReader(data), int64(limit)))
}

// FirstWeight returns the first weight and how many bytes follow it.
func FirstWeight(data []byte) (uint32, int, error) {
	r := bytes.NewReader(data)
	w, err := readWeight(r)
	return w, r.Len(), err
}

// ParseManifest reads a whole file.
func ParseManifest(data []byte) (*Manifest, error) {
	r := bytes.NewReader(data)
	m := &Manifest{}
	if err := binary.Read(r, binary.BigEndian, &m.Header); err != nil {
		return nil, fmt.Errorf("header: %w", err)
	}
	if m.Header.Version == 0 {
		return nil, ErrManifest
	}
	note, err := io.ReadAll(io.LimitReader(r, int64(m.Header.NoteSize)))
	if err != nil {
		return nil, err
	}
	if len(note) != int(m.Header.NoteSize) {
		return nil, fmt.Errorf("note has %d bytes: %w", len(note), ErrManifest)
	}
	m.Note = note
	for r.Len() >= 4 {
		w, err := readWeight(r)
		if err != nil {
			return nil, err
		}
		if w > 30_000 {
			m.Heavy++
		}
		m.Parcels++
	}
	m.Rest = r.Len()
	return m, nil
}

// Stamps reads the marks on a parcel. It keeps its first error.
type Stamps struct {
	data []byte
	pos  int
	Err  error
}

func (s *Stamps) take(n int) []byte {
	if s.Err != nil || n > len(s.data)-s.pos {
		s.Err = ErrManifest
		return nil
	}
	b := s.data[s.pos : s.pos+n]
	s.pos += n
	return b
}

// Next returns the next mark, or 0 after the end.
func (s *Stamps) Next() byte {
	b := s.take(1)
	if b == nil {
		return 0
	}
	return b[0]
}

// FirstStamps returns the first two marks.
func FirstStamps(data []byte) (byte, byte, error) {
	s := &Stamps{data: data}
	depot := s.Next()
	shift := s.Next()
	return depot, shift, s.Err
}

// Packer writes a manifest.
type Packer struct {
	buf   []byte
	Texts int
}

func (p *Packer) text(b []byte) {
	p.buf = append(p.buf, byte(len(b)))
	p.buf = append(p.buf, b...)
	p.Texts++
}

// PackNames writes the names of the sender and the receiver.
func PackNames(from, to []byte) ([]byte, int) {
	p := &Packer{}
	p.text(from)
	p.text(to)
	return p.buf, p.Texts
}

// PackWeight writes one weight behind its mark.
func PackWeight(mark byte, grams uint32) []byte {
	b := make([]byte, 5)
	b[0] = mark
	binary.BigEndian.PutUint32(b[1:], grams)
	return b
}
