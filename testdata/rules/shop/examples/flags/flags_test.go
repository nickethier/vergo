package flags

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"io"
	"math/bits"
)

type FlagSet struct{ words []uint64 }

func (s *FlagSet) HasFlag(i int) bool {
	return i >= 0 && i>>6 < len(s.words) && s.words[i>>6]&(uint64(1)<<(i&63)) != 0
}

func (s *FlagSet) NextFlag(from int) int {
	from = max(from, 0)
	for w := from >> 6; w < len(s.words); w++ {
		x := s.words[w]
		if w == from>>6 {
			x &= ^uint64(0) << (from & 63)
		}
		if x != 0 {
			return w<<6 + bits.TrailingZeros64(x)
		}
	}
	return -1
}

func (s *FlagSet) Count() (n int) {
	for _, w := range s.words {
		n += bits.OnesCount64(w)
	}
	return n
}

func RuleNextFlagIsSet(s FlagSet, from int) bool {
	n := s.NextFlag(from)
	return n == -1 || n >= from && s.HasFlag(n)
}

func RuleCountZero(s FlagSet) bool { return (s.Count() == 0) == (s.NextFlag(0) == -1) }

func (s *FlagSet) ReadBits(pos uint64, width int) (uint64, error) {
	if width < 0 || width > 64 {
		return 0, errors.New("width")
	}
	total := uint64(len(s.words)) * 64
	if pos > total || uint64(width) > total-pos {
		return 0, errors.New("range")
	}
	if width == 0 {
		return 0, nil
	}
	off := pos & 63
	v := s.words[pos>>6] >> off
	if off+uint64(width) > 64 {
		v |= s.words[pos>>6+1] << (64 - off)
	}
	if width < 64 {
		v &= 1<<width - 1
	}
	return v, nil
}

func RuleReadBitsFits(s FlagSet, pos uint64, width int) bool {
	v, err := s.ReadBits(pos, width)
	return err != nil || width == 64 || v < 1<<width
}

func (s *FlagSet) WriteBits(pos uint64, w uint8, v uint64) {
	m := uint64(1)<<w - 1
	s.words[pos>>6] = s.words[pos>>6]&^(m<<(pos&63)) | (v&m)<<(pos&63)
}

func RuleWriteBits(n uint16, pos uint64, w uint8, v uint64) bool {
	if w > 64 || pos&63+uint64(w) > 64 || pos >= uint64(n) {
		return true
	}
	b := &FlagSet{make([]uint64, (uint64(n)+63)/64)}
	b.WriteBits(pos, w, v)
	return w == 64 || b.words[pos>>6]>>(pos&63)&(1<<w-1) == v&(1<<w-1)
}

func decodeByte(fn func() (byte, error)) (byte, error) { return fn() }
func ReadOne(r io.ByteReader) (byte, error)            { return decodeByte(r.ReadByte) }
func RuleReadOne(data []byte) bool {
	b, err := ReadOne(bytes.NewReader(data))
	return len(data) == 0 && err == io.EOF || len(data) > 0 && b == data[0]
}

func RuleReaderDirect(data []byte) bool {
	r := bytes.NewReader(data)
	b, err := r.ReadByte()
	return len(data) == 0 && err == io.EOF || len(data) > 0 && b == data[0]
}

type StreamBox struct{ r io.Reader }

func RuleStreamBox(data []byte) bool {
	s := &StreamBox{r: bytes.NewReader(data)}
	out, err := io.ReadAll(s.r)
	return err == nil && len(out) == len(data)
}

func EncodeTag(val any) ([]byte, error) {
	if v, ok := val.(int32); ok {
		return []byte{byte(v)}, nil
	}
	return nil, fmt.Errorf("%T bad", val)
}
func RuleEncodeTag(a int32) bool { _, err := EncodeTag(a); return err == nil }

type Loader func() error
type Entry struct{ Load Loader }

func MakeLoader() Loader { return func() error { return nil } }
func RuleLoader(x int) bool {
	e := Entry{Load: MakeLoader()}
	return e.Load != nil || x == 0
}

func WaitCancel(ctx context.Context) error {
	select {
	case <-ctx.Done():
		return ctx.Err()
	default:
		return nil
	}
}
func RuleWaitCancel(x int) bool { return WaitCancel(context.Background()) == nil || x == 0 }
