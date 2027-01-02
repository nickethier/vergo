package sharedreader

import (
	"bytes"
	"encoding/binary"
	"io"
)

func next(r *bytes.Reader) (byte, error) { return r.ReadByte() }

func pair(r *bytes.Reader) (uint16, error) {
	n := uint16(0x1234)
	err := binary.Read(r, binary.BigEndian, &n)
	return n, err
}

func payload(r *bytes.Reader, n byte) (byte, error) {
	buf := make([]byte, int(n))
	_, err := io.ReadFull(r, buf)
	if n == 0 {
		return 0, err
	}
	return buf[0], err
}

func Message(p []byte) (byte, int, bool, bool, bool) {
	r := bytes.NewReader(p)
	n, err := next(r)
	if err != nil {
		return 0, r.Len(), false, err == io.EOF, err == io.ErrUnexpectedEOF
	}
	v, err := payload(r, n)
	return v, r.Len(), err == nil, err == io.EOF, err == io.ErrUnexpectedEOF
}

func Header(p []byte) (uint16, int, bool, bool, bool) {
	r := bytes.NewReader(p)
	_, _ = next(r)
	v, err := pair(r)
	return v, r.Len(), err == nil, err == io.EOF, err == io.ErrUnexpectedEOF
}

func Two(p []byte) (byte, int, bool) {
	r := bytes.NewReader(p)
	_, _ = next(r)
	v, err := next(r)
	return v, r.Len(), err == nil
}

func Unread(p []byte) (int, bool) {
	r := bytes.NewReader(p)
	_, _, _ = r.ReadRune()
	_, _ = next(r)
	err := r.UnreadRune()
	return r.Len(), err == nil
}

func Fill(p []byte) (int, byte, byte, int, bool) {
	r := bytes.NewReader(p)
	b := []byte{7, 8}
	n, err := r.Read(b)
	return n, b[0], b[1], r.Len(), err == io.EOF
}

type wrapper struct{ r *bytes.Reader }

func (w wrapper) Read(b []byte) (int, error) { return w.r.Read(b) }

func asserted(r io.Reader) (byte, bool) {
	br, ok := r.(io.ByteReader)
	if !ok {
		return 0, false
	}
	v, _ := br.ReadByte()
	return v, true
}

func Yes(p []byte) (byte, bool) { r := bytes.NewReader(p); return asserted(r) }

func No(p []byte) (byte, bool) { r := bytes.NewReader(p); return asserted(wrapper{r}) }

func Zero(p []byte) (int, bool) {
	r := bytes.NewReader(p)
	_, _, _ = r.ReadRune()
	_, _ = r.Read(nil)
	err := r.UnreadRune()
	return r.Len(), err == nil
}
