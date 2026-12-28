package wire

import (
	"bytes"
	"encoding/binary"
	"errors"
	"io"
)

func ReadVarNull(r io.ByteReader) (int32, bool, error) {
	var v uint32
	for i := 0; i < 5; i++ {
		b, err := r.ReadByte()
		if err != nil {
			return 0, false, err
		}
		if i == 0 && b == 0x80 {
			return 0, true, nil
		}
		v |= uint32(b&0x7f) << (7 * i)
		if b < 0x80 {
			return int32(v), false, nil
		}
	}
	return 0, false, errors.New("too long")
}

func RuleVarNull(data []byte) bool {
	_, null, err := ReadVarNull(bytes.NewReader(data))
	return err != nil || !null || len(data) > 0 && data[0] == 0x80
}

func MixInt(key int32) int32 {
	k := uint32(key)
	k = ^k + (k << 15)
	k ^= k >> 12
	k += k << 2
	k ^= k >> 4
	k *= 2057
	k ^= k >> 16
	return int32(k)
}
func RuleMixInt(a, b int32) bool { return a == b || MixInt(a) != MixInt(b) }

func BoundedReadAll(p []byte) ([]byte, error) {
	return io.ReadAll(io.LimitReader(bytes.NewReader(p), 1024))
}
func RuleBoundedReadAll(data []byte) bool {
	out, err := BoundedReadAll(data)
	return err != nil || len(out) <= 1024
}

type Opener func() error
type Item struct{ Open Opener }

func MakeOpener() Opener { return func() error { return nil } }
func RuleClosureSlice(x int) bool {
	var items []Item
	if x != 0 {
		items = append(items, Item{Open: MakeOpener()})
	}
	return len(items) <= 1
}

func ReadHeaderVer(r io.Reader) (int32, error) {
	lim := &io.LimitedReader{R: r, N: 64}
	var v int32
	err := binary.Read(lim, binary.BigEndian, &v)
	return v, err
}
func RuleHeaderVer(data []byte) bool {
	_, err := ReadHeaderVer(bytes.NewReader(data))
	return len(data) >= 4 || err != nil
}

type oneByteReader struct{ r io.Reader }

func (o oneByteReader) ReadByte() (byte, error) {
	var b [1]byte
	_, err := io.ReadFull(o.r, b[:])
	return b[0], err
}
func AsByteReader(r io.Reader) io.ByteReader {
	if br, ok := r.(io.ByteReader); ok {
		return br
	}
	return oneByteReader{r}
}
func RuleInterfaceAssert(data []byte) bool {
	_, err := AsByteReader(bytes.NewReader(data)).ReadByte()
	return len(data) > 0 || err != nil
}
