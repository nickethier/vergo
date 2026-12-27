package p

import (
	"bytes"
	"encoding/binary"
	"errors"
	"io"
	"strings"
)

type box struct {
	r io.ByteReader
	n int
}

func (b *box) next() (byte, error) { b.n++; return b.r.ReadByte() }
func mk(r io.ByteReader) *box      { return &box{r: r} }
func Plain(d []byte) (byte, bool) {
	b := mk(bytes.NewReader(d))
	b.next()
	x, err := b.next()
	return x, err != nil
}
func Alias(d []byte) int {
	r := bytes.NewReader(d)
	b := mk(r)
	r.ReadByte()
	x, _ := b.next()
	return int(x)
}
func Alias2(d []byte) int {
	r := bytes.NewReader(d)
	b := mk(r)
	c := mk(r)
	b.next()
	x, _ := c.next()
	return int(x)
}
func Copy(d []byte) int {
	b := mk(bytes.NewReader(d))
	c := *b
	c.next()
	x, _ := b.next()
	return int(x)
}

type vbox struct{ r *bytes.Reader }

func Val(d []byte) int {
	b := vbox{r: bytes.NewReader(d)}
	b.r.ReadByte()
	x, _ := b.r.ReadByte()
	return int(x)
}
func ValCopy(d []byte) int {
	b := vbox{r: bytes.NewReader(d)}
	c := b
	c.r.ReadByte()
	x, _ := b.r.ReadByte()
	return int(x)
}
func use(b vbox) int       { x, _ := b.r.ReadByte(); return int(x) }
func ValArg(d []byte) int  { b := vbox{r: bytes.NewReader(d)}; use(b); return use(b) }
func (b vbox) get() int    { x, _ := b.r.ReadByte(); return int(x) }
func ValRecv(d []byte) int { b := vbox{r: bytes.NewReader(d)}; b.get(); return b.get() }
func Loop(d []byte, k int) int {
	r := bytes.NewReader(d)
	s := 0
	for range k % 3 {
		b := &vbox{r: r}
		x, _ := b.r.ReadByte()
		s = s*3 + int(x)
	}
	return s
}
func LoopIn(d []byte, k int) int {
	s := 0
	for range k % 3 {
		r := bytes.NewReader(d)
		b := &vbox{r: r}
		x, _ := b.r.ReadByte()
		s = s*3 + int(x)
	}
	return s
}
func LoopMk(d []byte, k int) int {
	s := 0
	for range k % 3 {
		b := mk(bytes.NewReader(d))
		b.next()
		x, _ := b.next()
		s = s*3 + int(x) + b.n
	}
	return s
}
func Set(d, e []byte) int {
	b := &vbox{r: bytes.NewReader(d)}
	old := b.r
	b.r = bytes.NewReader(e)
	old.ReadByte()
	x, _ := b.r.ReadByte()
	return int(x)
}
func Zero(d []byte, k bool) int {
	b := &vbox{}
	if k {
		b.r = bytes.NewReader(d)
	}
	x, _ := b.r.ReadByte()
	return int(x)
}
func Keep(d []byte) int {
	b := &vbox{r: bytes.NewReader(d)}
	r := b.r
	r.ReadByte()
	x, _ := b.r.ReadByte()
	return int(x)
}
func IsNil(d []byte) bool { b := &vbox{r: bytes.NewReader(d)}; return b.r == nil }
func Clo(d []byte) int {
	r := bytes.NewReader(d)
	f := func() *vbox { return &vbox{r: r} }
	a, b := f(), f()
	a.r.ReadByte()
	x, _ := b.r.ReadByte()
	return int(x)
}

type lexer struct {
	s  string
	at int
}

func newLexer(s string) *lexer { l := &lexer{s: s}; l.at = 1; return l }
func (l *lexer) next() byte {
	if l.at >= len(l.s) {
		return 0
	}
	l.at++
	return l.s[l.at-1]
}

type parser struct {
	lex  *lexer
	errs int
	err  error
}

func newParser(s string) *parser { return &parser{lex: newLexer(s)} }
func (p *parser) two() int {
	a := p.lex.next()
	b := p.lex.next()
	if b == 0 {
		p.errs++
		p.err = io.ErrUnexpectedEOF
	}
	return int(a)<<8 | int(b)
}
func Parse(s string) (int, int, bool) {
	p := newParser(s)
	x := p.two()
	y := p.two()
	return x ^ y, p.errs, p.err == io.ErrUnexpectedEOF
}
func skip(l *lexer)     { l.at += 2 }
func Skip(s string) int { p := newParser(s); skip(p.lex); return int(p.lex.next()) + p.lex.at }

type sbox struct{ r io.Reader }

func (s *sbox) all() ([]byte, error) { return io.ReadAll(s.r) }
func All(d []byte) (int, bool) {
	s := &sbox{r: bytes.NewReader(d)}
	a, err := s.all()
	b, _ := s.all()
	return len(a)*10 + len(b), err != nil
}
func AllStr(d string) (int, bool) {
	s := sbox{r: strings.NewReader(d)}
	a, err := s.all()
	n := 0
	for _, c := range a {
		n = n*7 + int(c)
	}
	return n, err != nil
}
func Rest(d []byte) (int, bool) {
	r := bytes.NewReader(d)
	r.ReadByte()
	a, _ := io.ReadAll(r)
	err := r.UnreadByte()
	b, _ := io.ReadAll(r)
	return len(a)*10 + len(b), err != nil
}
func RestRune(d []byte) (int, bool, bool) {
	r := bytes.NewReader(d)
	r.ReadRune()
	a, _ := io.ReadAll(r)
	err := r.UnreadRune()
	return len(a), a == nil, err != nil
}
func ReuseA(d []byte) int {
	r := bytes.NewReader(d)
	a, _ := io.ReadAll(r)
	if len(a) > 0 {
		a[0]++
	}
	r.UnreadByte()
	x, _ := r.ReadByte()
	return int(x)
}
func AllApp(d []byte) int {
	a, _ := io.ReadAll(bytes.NewReader(d))
	b := append(a, 1)
	c := append(a, 2)
	return int(b[len(a)]) + 3*int(c[len(a)])
}

type hdr struct {
	kind byte
	n    uint64
}
type dec struct {
	r   *bytes.Reader
	err error
}

func newDec(d []byte) *dec { return &dec{r: bytes.NewReader(d)} }
func (d *dec) byte() byte {
	if d.err != nil {
		return 0
	}
	b, err := d.r.ReadByte()
	d.err = err
	return b
}
func (d *dec) uvarint() uint64 {
	if d.err != nil {
		return 0
	}
	n, err := binary.ReadUvarint(d.r)
	d.err = err
	return n
}
func decode(b []byte) (hdr, error) {
	d := newDec(b)
	h := hdr{kind: d.byte()}
	h.n = d.uvarint()
	return h, d.err
}
func Decode(b []byte) (int, bool, bool) {
	h, err := decode(b)
	return int(h.kind)*1000 + int(h.n%1000), err == nil, errors.Is(err, io.EOF)
}
func asrt(b *sbox) int {
	br, ok := b.r.(io.ByteReader)
	if !ok {
		return -1
	}
	x, _ := br.ReadByte()
	return int(x)
}
func Asrt(d []byte) int { b := &sbox{r: bytes.NewReader(d)}; asrt(b); return asrt(b) }

type nest struct{ in vbox }

func Nest(d []byte) int {
	n := nest{in: vbox{r: bytes.NewReader(d)}}
	m := n
	m.in.r.ReadByte()
	x, _ := n.in.r.ReadByte()
	return int(x)
}

type other vbox

func Other(d []byte) int {
	b := &vbox{r: bytes.NewReader(d)}
	o := (*other)(b)
	c := *o
	c.r.ReadByte()
	x, _ := b.r.ReadByte()
	return int(x)
}
func Slice(d []byte) int {
	l := []*vbox{{r: bytes.NewReader(d)}}
	l[0].r.ReadByte()
	x, _ := l[0].r.ReadByte()
	return int(x)
}

var glob = 3

func bump(b *vbox) int { glob++; return glob }
func Glob(d []byte) int {
	b := &vbox{r: bytes.NewReader(d)}
	x, _ := b.r.ReadByte()
	return int(x) + glob
}

var errs = errors.New("x")

func ErrV(d []byte) bool {
	b := &vbox{r: bytes.NewReader(d)}
	_, err := b.r.ReadByte()
	if err != nil {
		err = errs
	}
	return err == errs
}
