// Package p has decoders and buffers that calls fill.
package p

import (
	"bytes"
	"encoding/binary"
	"errors"
	"io"
	"strings"
)

var ErrBad = errors.New("bad")

type Dec struct {
	r     io.Reader
	order binary.ByteOrder
	buf   [4]byte
	n     int
	err   error
	last  []byte
}

func NewDec(r io.Reader) *Dec { return &Dec{r: r, order: binary.LittleEndian} }
func (d *Dec) fill(n int) []byte {
	if d.err != nil {
		return nil
	}
	m, err := io.ReadFull(d.r, d.buf[:n])
	d.n += m
	if err != nil {
		d.err = err
		return nil
	}
	return d.buf[:n]
}
func (d *Dec) U8() uint8 {
	if b := d.fill(1); b != nil {
		return b[0]
	}
	return 0
}
func (d *Dec) U16() uint16 {
	b := d.fill(2)
	if b == nil {
		return 7
	}
	return d.order.Uint16(b)
}
func (d *Dec) Keep(n int) {
	if n <= 4 && n >= 0 {
		b := d.fill(n)
		d.last = append(d.last, b...)
	}
}
func Dec1(data []byte) (uint8, uint16, int, bool) {
	d := NewDec(bytes.NewReader(data))
	a, b := d.U8(), d.U16()
	return a, b, d.n, d.err == io.ErrUnexpectedEOF
}
func Dec2(data []byte) ([]byte, uint8, uint8) {
	d := NewDec(bytes.NewReader(data))
	d.Keep(2)
	x := d.U8()
	d.Keep(int(x % 4))
	return d.last, x, d.buf[0]
}
func Dec3(data []byte) uint16 {
	r := bytes.NewReader(data)
	d := NewDec(r)
	x := d.U16()
	return x + uint16(r.Len())
}
func Dec4(data []byte) (int, uint8) {
	r := bytes.NewReader(data)
	if len(data) > 2 {
		d := NewDec(r)
		d.U16()
	}
	b, _ := r.ReadByte()
	return r.Len(), b
}
func ArrayKeeps(data []byte) (byte, byte, [4]byte) {
	var b [4]byte
	r := bytes.NewReader(data)
	io.ReadFull(r, b[:2])
	c := b
	io.ReadFull(r, b[1:3])
	return b[1], c[1], b
}
func Partial(data []byte) ([]byte, int, bool) {
	b := []byte{1, 2, 3, 4, 5}
	n, err := io.ReadFull(bytes.NewReader(data), b)
	return b, n, err != nil
}
func PartialWin(data []byte) ([]byte, int, error) {
	b := []byte{1, 2, 3, 4, 5}
	n, err := io.ReadFull(bytes.NewReader(data), b[1:4])
	return b, n, err
}
func PartialArr(data []byte) ([3]byte, error) {
	b := [3]byte{1, 2, 3}
	_, err := io.ReadFull(strings.NewReader(string(data)), b[:])
	return b, err
}
func ReadTwice(data []byte) ([]byte, int, int, bool) {
	r := bytes.NewReader(data)
	b := make([]byte, 3)
	n, _ := r.Read(b)
	m, err := r.Read(b[1:])
	return b, n, m, err == io.EOF
}
func Limit1(data []byte, n int8) ([]byte, int, bool) {
	r := bytes.NewReader(data)
	b, err := io.ReadAll(io.LimitReader(r, int64(n)))
	return b, r.Len(), err != nil
}
func Limit2(data []byte, n int8) ([]byte, int64, int, bool) {
	r := bytes.NewReader(data)
	l := &io.LimitedReader{R: r, N: int64(n)}
	b := make([]byte, 3)
	_, err := io.ReadFull(l, b)
	return b, l.N, r.Len(), err == io.ErrUnexpectedEOF
}
func Limit3(data []byte, n, m uint8) ([]byte, []byte, int) {
	r := strings.NewReader(string(data))
	l := io.LimitReader(io.LimitReader(r, int64(n%6)), int64(m%6))
	a := make([]byte, 2)
	io.ReadFull(l, a)
	b, _ := io.ReadAll(l)
	return a, b, r.Len()
}
func Limit4(data []byte) (uint16, []byte, bool) {
	r := bytes.NewReader(data)
	var x uint16
	if err := binary.Read(io.LimitReader(r, 3), binary.BigEndian, &x); err != nil {
		return 9, nil, true
	}
	rest, _ := io.ReadAll(r)
	return x, rest, false
}
func Unread(data []byte) (byte, error) {
	r := bytes.NewReader(data)
	io.ReadFull(r, make([]byte, 2))
	if err := r.UnreadByte(); err != nil {
		return 0, err
	}
	return r.ReadByte()
}
func Runes(data []byte) (rune, bool, int) {
	r := bytes.NewReader(data)
	c, _, _ := r.ReadRune()
	io.ReadAll(r)
	return c, r.UnreadRune() == nil, r.Len()
}
func RunesFull(data []byte) (bool, int) {
	r := bytes.NewReader(data)
	r.ReadRune()
	io.ReadFull(r, nil)
	a := r.UnreadRune() == nil
	return a, r.Len()
}

type Head struct {
	A uint8
	B int16
	C [2]uint8
	D bool
	E int8
	F uint32
}

func ReadHead(data []byte) (Head, bool) {
	h := Head{A: 3, F: 9}
	err := binary.Read(bytes.NewReader(data), binary.BigEndian, &h)
	return h, err != nil
}
func ReadNums(data []byte) (a int8, b bool, c int32, d uint16, e bool) {
	r := bytes.NewReader(data)
	c = 5
	for _, err := range []error{binary.Read(r, binary.LittleEndian, &a)} {
		e = err != nil
	}
	return
}
func ReadNums2(data []byte) (a int8, b bool, c int32, d uint16, err error) {
	r := bytes.NewReader(data)
	c, d = 5, 6
	if err = binary.Read(r, binary.LittleEndian, &a); err != nil {
		return
	}
	if err = binary.Read(r, binary.LittleEndian, &b); err != nil {
		return
	}
	if err = binary.Read(r, binary.LittleEndian, &d); err != nil {
		return
	}
	err = binary.Read(r, binary.BigEndian, &c)
	return
}
func ReadBytes(data []byte) ([]byte, bool) {
	b := []byte{1, 2, 3}
	err := binary.Read(bytes.NewReader(data), binary.BigEndian, b)
	return b, err != nil
}

func reverse(xs []int) {
	for i, j := 0, len(xs)-1; i < j; i, j = i+1, j-1 {
		xs[i], xs[j] = xs[j], xs[i]
	}
}
func Rev(a, b, c int) []int {
	xs := []int{a, b, c, 4}
	reverse(xs)
	reverse(xs[1:3])
	return xs
}
func InsertAt(a, b, c int, i uint8) []int {
	xs := make([]int, 4)
	xs[0], xs[1], xs[2] = a, b, c
	k := int(i % 4)
	n := copy(xs[k+1:], xs[k:])
	xs[k] = n
	return xs
}
func RemoveAt(a, b, c int, i uint8) []int {
	xs := []int{a, b, c}
	k := int(i % 3)
	n := copy(xs[k:], xs[k+1:])
	return append(xs[:k+n], 77)
}
func set(b []byte, i int, v byte) bool {
	if i >= len(b) {
		return false
	}
	b[i] = v
	return true
}
func SetLoop(data []byte) []byte {
	out := make([]byte, 4)
	for i, x := range data {
		if !set(out, i, x+1) {
			break
		}
	}
	return out
}
func SetWin(v byte, i uint8) []byte {
	out := []byte{1, 2, 3, 4}
	set(out[1:3], int(i), v)
	return out
}
func PutAll(a uint16, b uint32) []byte {
	out := make([]byte, 7)
	binary.BigEndian.PutUint16(out, a)
	binary.LittleEndian.PutUint32(out[2:], b)
	out[6] = out[0] + 1
	return out
}
func PutShort(a uint16, n uint8) []byte {
	out := make([]byte, n%4)
	binary.BigEndian.PutUint16(out[1:], a)
	return out
}

type one struct{ r io.Reader }

func (o one) Read(p []byte) (int, error) { return o.r.Read(p) }
func (o one) ReadByte() (byte, error) {
	var b [1]byte
	_, err := io.ReadFull(o.r, b[:])
	return b[0], err
}
func wrap(r io.Reader) io.ByteReader {
	if b, ok := r.(io.ByteReader); ok {
		return b
	}
	return one{r}
}
func Wrap1(data []byte) (byte, byte, int) {
	r := bytes.NewReader(data)
	l := io.LimitReader(r, 1)
	b := wrap(l)
	x, _ := b.ReadByte()
	y, _ := b.ReadByte()
	return x, y, r.Len()
}
func Wrap2(data []byte) (byte, byte, int) {
	r := strings.NewReader(string(data))
	b := wrap(r)
	x, _ := b.ReadByte()
	y, _ := r.ReadByte()
	return x, y, r.Len()
}
func varint(r io.ByteReader) (uint32, error) {
	var v uint32
	for i := 0; i < 3; i++ {
		b, err := r.ReadByte()
		if err != nil {
			return v, err
		}
		v |= uint32(b&3) << (2 * i)
		if b < 0x80 {
			return v, nil
		}
	}
	return v, ErrBad
}
func Items(data []byte) ([][]byte, int, error) {
	r := bytes.NewReader(data)
	var out [][]byte
	for r.Len() > 0 {
		n, err := varint(r)
		if err != nil {
			return out, r.Len(), err
		}
		b := make([]byte, n%4)
		if _, err := io.ReadFull(r, b); err != nil {
			return out, r.Len(), err
		}
		out = append(out, b)
	}
	return out, r.Len(), nil
}

type Img struct {
	W, H uint8
	Tag  [2]byte
	Body []byte
	N    int
	Done bool
}

func (m *Img) head(d []byte) error {
	if len(d) < 2 {
		return ErrBad
	}
	m.W, m.H = d[0], d[1]
	m.N++
	return nil
}
func readImg(r io.Reader) (*Img, error) {
	m := &Img{}
	for !m.Done {
		var k uint8
		if err := binary.Read(r, binary.BigEndian, &k); err != nil {
			return nil, err
		}
		d, err := io.ReadAll(io.LimitReader(r, int64(k%4)))
		if err != nil || len(d) != int(k%4) {
			return nil, ErrBad
		}
		m.N++
		switch k >> 6 {
		case 0:
			if err := m.head(d); err != nil {
				return nil, err
			}
		case 1:
			m.Body = append(m.Body, d...)
		case 2:
			copy(m.Tag[:], d)
		default:
			m.Done = true
		}
	}
	return m, nil
}
func ImgParts(data []byte) (uint8, []byte, int, byte, bool) {
	m, err := readImg(bytes.NewReader(data))
	if err != nil {
		return 0, nil, 0, 0, true
	}
	return m.W, m.Body, m.N, m.Tag[1], false
}
func ImgPanics(data []byte) int {
	m, _ := readImg(bytes.NewReader(data))
	return m.N
}
func ImgChange(data []byte) (int, uint8) {
	m, err := readImg(bytes.NewReader(data))
	if err != nil {
		return 1, 1
	}
	m.head([]byte{4, 5})
	return m.N, m.H
}
func Alias1(data []byte) (byte, byte) {
	r := bytes.NewReader(data)
	q := r
	a, _ := r.ReadByte()
	b, _ := q.ReadByte()
	return a, b
}
func Order1(data []byte) (byte, int) {
	r := bytes.NewReader(data)
	d := NewDec(r)
	x := d.U8() + d.U8()*2
	return x, d.n
}
func Short(data []byte) bool {
	d := NewDec(bytes.NewReader(data))
	return d.U8() > 9 && d.U8() > 9 || d.U8() > 100
}
func Sw(data []byte) int {
	d := NewDec(bytes.NewReader(data))
	for {
		switch d.U8() % 4 {
		case 0:
			return d.n
		case 1:
			d.U16()
			continue
		case 2:
			if d.err != nil {
				break
			}
			d.n += 10
		}
		if d.err != nil {
			return -d.n
		}
	}
}

type Out struct {
	buf []byte
	n   int
	all [][]byte
}

func (o *Out) add(b byte) { o.buf = append(o.buf, b); o.n++ }
func (o *Out) addAll(b []byte) {
	for _, x := range b {
		o.add(x)
	}
}
func (o *Out) u16(v uint16)        { o.buf = binary.BigEndian.AppendUint16(o.buf, v) }
func (o *Out) patch(i int, b byte) { o.buf[i] = b }
func Out1(data []byte) ([]byte, int) {
	o := &Out{}
	o.add(3)
	o.addAll(data)
	o.add(4)
	return o.buf, o.n
}
func Out2(data []byte) ([]byte, []byte) {
	o := &Out{}
	o.addAll(data)
	x := o.buf
	o.add(1)
	y := append(x, 2)
	return o.buf, y
}
func Out3(data []byte) ([]byte, []byte) {
	o := &Out{buf: data}
	o.add(1)
	return o.buf, data
}
func Out4(data []byte) []byte {
	o := &Out{buf: make([]byte, 0, 8)}
	o.addAll(data)
	o.patch(0, 9)
	return o.buf
}
func Out5(data []byte) ([]byte, []byte) {
	o := &Out{buf: []byte{1}}
	keep := o.buf
	for range data {
		o.add(2)
	}
	return keep, o.buf
}
func Out6(a uint16, data []byte) []byte {
	o := &Out{}
	o.u16(a)
	for i := range data {
		o.add(data[i])
		if i == 3 {
			o = &Out{n: 3}
		}
	}
	return o.buf
}
func (o *Out) take() []byte { b := o.buf; o.buf = nil; return b }
func Out7(data []byte) ([]byte, []byte) {
	o := &Out{}
	o.addAll(data)
	a := o.take()
	o.add(1)
	return a, o.buf
}
func (o *Out) peek() []byte { return o.buf }
func Out8(data []byte) ([]byte, []byte) {
	o := &Out{}
	o.addAll(data)
	a := o.peek()
	o.add(1)
	a = append(a, 2)
	return a, o.buf
}

func Late1(data []byte) ([]byte, int) {
	r := bytes.NewReader(data)
	buf := []byte{9, 9, 9, 9}
	if _, err := io.ReadFull(r, buf[1:3]); err != nil {
		return buf, r.Len()
	}
	n, err := r.ReadByte()
	if err != nil {
		return buf, int(n)
	}
	return append(buf, n), r.Len()
}
func Late2(data []byte) (out []byte, err error) {
	r := bytes.NewReader(data)
	out = []byte{9, 9, 9, 9}
	k, err := io.ReadFull(r, out[:3])
	if err != nil {
		return
	}
	out[k] = 7
	var x uint16
	err = binary.Read(r, binary.LittleEndian, &x)
	if err != nil {
		return
	}
	out = append(out, byte(x))
	return
}
func Late3(data []byte) ([]byte, uint16) {
	r := bytes.NewReader(data)
	b := make([]byte, 3)
	x := uint16(5)
	for i := 0; i < 3; i++ {
		_, err := io.ReadFull(r, b)
		if err != nil {
			break
		}
		if err := binary.Read(r, binary.BigEndian, &x); err != nil {
			continue
		}
		b[0] += byte(x)
	}
	return b, x
}
func Late4(data []byte) ([]byte, []byte, bool) {
	r := bytes.NewReader(data)
	b := make([]byte, 2)
	keep := b
	if _, err := io.ReadFull(r, b[:1]); err != nil {
		return keep, nil, true
	}
	if err := binary.Read(r, binary.BigEndian, b); err != nil {
		return keep, b, err == io.EOF
	}
	return keep, b, false
}
func fillBoth(r *bytes.Reader, b []byte) error {
	if _, err := io.ReadFull(r, b[:2]); err != nil {
		return err
	}
	if _, err := io.ReadFull(r, b[2:]); err != nil {
		return err
	}
	return nil
}
func Late5(data []byte, k uint8) ([]byte, bool, int) {
	r := bytes.NewReader(data)
	b := make([]byte, 2+int(k%4))
	err := fillBoth(r, b)
	return b, err != nil, r.Len()
}

type Bag struct {
	list []byte
	n    int
}

func (b *Bag) put(x byte) { b.list = append(b.list, x); b.n++ }

func Loop1(data []byte) ([]byte, []byte) {
	b := &Bag{}
	var saved []byte
	for _, x := range data {
		b.put(x)
		if x > 200 {
			saved = b.list
		}
	}
	return saved, b.list
}
func collect(data []byte) *Bag {
	b := &Bag{list: make([]byte, 0, 100)}
	var last []byte
	for _, x := range data {
		if x == 7 {
			b.n = len(last)
			return b
		}
		b.list = append(b.list, x)
		last = b.list
	}
	return b
}
func Loop2(data []byte) ([]byte, int) {
	b := collect(data)
	b.put(1)
	return b.list, b.n
}
func wrapBag(d []byte) *Bag { return &Bag{list: d} }
func Loop3(data []byte) ([]byte, []byte) {
	d := append([]byte(nil), data...)
	b := wrapBag(d)
	b.put(3)
	return append(d, 4), b.list
}
func Loop4(data []byte, m map[string][]byte) ([]byte, []byte) {
	b := &Bag{list: m["x"]}
	for _, x := range data {
		b.put(x)
	}
	return b.list, m["x"]
}
func swapBags(a, b *Bag) { a.list, b.list = b.list, a.list }
func Loop5(data []byte) ([]byte, []byte) {
	a, b := &Bag{}, &Bag{}
	for _, x := range data {
		a.put(x)
		b.put(x + 1)
		b.put(x)
	}
	swapBags(a, b)
	a.put(9)
	return a.list, b.list
}
func copyBag(a *Bag) *Bag { return &Bag{list: a.list, n: a.n} }
func Loop6(data []byte) ([]byte, []byte) {
	a := &Bag{list: make([]byte, 0, 50)}
	for _, x := range data {
		a.put(x)
	}
	b := copyBag(a)
	a.put(1)
	b.put(2)
	return a.list, b.list
}
