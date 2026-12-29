package main

import "testing"

const stepSource = `package pay

import (
	"errors"
	"io"
	"sync"
)

var (
	errTaken = errors.New("taken")
	errFull  = errors.New("full")
	errLong  = errors.New("too long")
)

type seat struct {
	owner, room string
	row         int
	used        bool
}

type usage struct{ used, all int }

// Plan keeps three maps in step.
type Plan struct {
	mu     sync.Mutex
	limit  int
	seats  map[string]seat
	rooms  map[string]usage
	owners map[string]int
}

func NewPlan(limit int) *Plan {
	return &Plan{limit: limit, seats: make(map[string]seat), rooms: make(map[string]usage), owners: make(map[string]int)}
}

func (p *Plan) Reserve(id, owner, room string) error {
	p.mu.Lock()
	defer p.mu.Unlock()
	if s, ok := p.seats[id]; ok {
		if s.owner != owner {
			return errTaken
		}
		return nil
	}
	u := p.rooms[room]
	if p.limit > 0 && u.used >= p.limit {
		return errFull
	}
	p.seats[id] = seat{owner: owner, room: room, row: u.all, used: true}
	u.used++
	u.all++
	p.rooms[room] = u
	p.owners[owner]++
	return nil
}

func (p *Plan) Leave(id string) {
	p.mu.Lock()
	defer p.mu.Unlock()
	s, ok := p.seats[id]
	if !ok || !s.used {
		return
	}
	s.used = false
	p.seats[id] = s
	u := p.rooms[s.room]
	u.used--
	p.rooms[s.room] = u
	p.owners[s.owner]--
}

func (p *Plan) Used(room string) int {
	p.mu.Lock()
	defer p.mu.Unlock()
	return p.rooms[room].used
}

type Label struct {
	width, height, copies, gap int
	name, unit                 string
	bold, sized                bool
}

type Option struct{ set func(*Label) }

func Copies(n int) Option {
	n = min(max(n, 1), 99)
	return Option{func(l *Label) { l.copies = n }}
}

func Named(name string) Option { return Option{func(l *Label) { l.name, l.bold = name, true }} }

func Size(width, height int, unit string) Option {
	return Option{func(l *Label) { l.width, l.height, l.unit, l.sized = width, height, unit, true }}
}

func NewLabel(options ...Option) Label {
	l := Label{copies: 1, gap: 2, unit: "mm"}
	for _, o := range options {
		if o.set != nil {
			o.set(&l)
		}
	}
	return l
}

func (l Label) Copies() int { return l.copies }
func (l Label) Gap() int    { return l.gap }
func (l Label) Size() (int, int, string) {
	if !l.sized {
		return 50, 20, "mm"
	}
	return l.width, l.height, l.unit
}
func (l Label) Name() string {
	if !l.bold {
		return "label"
	}
	return l.name
}

// Read reads a number in groups of seven bits.
func Read(r io.ByteReader) (n uint32, err error) {
	for i := 0; i < 5; i++ {
		b, err := r.ReadByte()
		if err != nil {
			return 0, err
		}
		n |= uint32(b&0x7f) << (7 * i)
		if b < 0x80 {
			return n, nil
		}
	}
	return 0, errLong
}
`

const stepTests = `package pay

import "bytes"

func RuleReserveTwice(limit int, id, owner, other, room string) bool {
	p := NewPlan(limit)
	if p.Reserve(id, owner, room) != nil || p.Reserve(id, owner, room) != nil {
		return false
	}
	return other == owner || p.Reserve(id, other, room) == errTaken
}

func RuleLeaveTwice(limit int, id, owner, room string) bool {
	p := NewPlan(limit)
	if p.Reserve(id, owner, room) != nil || p.Used(room) != 1 {
		return false
	}
	p.Leave(id)
	p.Leave(id)
	return p.Used(room) == 0
}

func RuleOptions(width, height, n int, name, unit string) bool {
	l := NewLabel(Size(width, height, unit), Copies(n), Named(name))
	w, h, u := l.Size()
	return w == width && h == height && u == unit && l.Name() == name &&
		l.Copies() >= 1 && l.Copies() <= 99 && l.Gap() == 2
}

func RuleReadNeedsData(data []byte) bool { _, err := Read(bytes.NewReader(data)); return err != nil || len(data) > 0 }
func RuleReadOne(data []byte) bool {
	n, err := Read(bytes.NewReader(data))
	return len(data) == 0 || data[0] >= 0x80 || err == nil && n == uint32(data[0])
}

func RuleFalseLeave(id, owner, room string) bool {
	p := NewPlan(1)
	if p.Reserve(id, owner, room) != nil {
		return true
	}
	p.Leave(id)
	return p.Reserve(id, owner, room) == nil && p.Used(room) == 1
}
func RuleFalseCopies(n int) bool { return NewLabel(Copies(n)).copies == n }
`

func TestStepRules(t *testing.T) {
	proveRules(t, stepSource, stepTests, 7)
}

const messageSource = `package pay

import (
	"bytes"
	"encoding/binary"
	"errors"
	"io"
)

var errShort = errors.New("short")

type Frame struct {
	Kind uint8
	Last bool
	Size uint16
}

func ReadFrame(data []byte) (f Frame, err error) {
	r := bytes.NewReader(data)
	var head [4]byte
	if _, err := io.ReadFull(r, head[:]); err != nil {
		return f, errShort
	}
	if head[0] == 0 {
		return f, errors.New("no kind")
	}
	return Frame{head[0], head[1] != 0, binary.BigEndian.Uint16(head[2:])}, nil
}

// ReadBody reads a frame with a body, whose checksum takes a loop over the body.
func ReadBody(data []byte) (body []byte, err error) {
	r := bytes.NewReader(data)
	f, err := ReadFrame(data)
	if err != nil {
		return nil, err
	}
	body = make([]byte, f.Size)
	if _, err := io.ReadFull(r, body); err != nil {
		return nil, err
	}
	if sum(body) != f.Kind {
		return nil, errShort
	}
	return body, nil
}

func sum(b []byte) (n uint8) {
	for _, c := range b {
		n = n*31 + c
	}
	return n
}

func Pack(mark byte, n uint32) []byte {
	b := make([]byte, 5)
	b[0] = mark
	binary.BigEndian.PutUint32(b[1:], n)
	return b
}

func Put(v uint16, buf []byte, off int) bool {
	if off+2 > len(buf) {
		return false
	}
	binary.BigEndian.PutUint16(buf[off:], v)
	return true
}
`

const messageTests = `package pay

import "encoding/binary"

func RuleFrameFields(kind, size uint8, last bool, body []byte) bool {
	flag := byte(0)
	if last {
		flag = 1
	}
	f, err := ReadFrame(append([]byte{kind, flag, 0, size}, body...))
	if kind == 0 {
		return err != nil
	}
	return err == nil && f == Frame{kind, last, uint16(size)}
}

func RulePackReadsBack(mark byte, n uint32) bool {
	b := Pack(mark, n)
	return b[0] == mark && binary.BigEndian.Uint32(b[1:]) == n
}

func RuleBodySize(data []byte) bool {
	body, err := ReadBody(data)
	return err != nil || len(body) <= len(data)
}

func RuleShortBody(data []byte) bool { _, err := ReadBody(data); return len(data) >= 4 || err != nil }

func RuleFalseEmpty(data []byte) bool { _, err := ReadFrame(data); return err == nil || len(data) == 0 }

func RulePutReadsBackShortSlices(v uint16, buf []byte, off int) bool {
	if off < 0 || off > len(buf) {
		return true
	}
	if !Put(v, buf, off) {
		return off+2 > len(buf)
	}
	return binary.BigEndian.Uint16(buf[off:]) == v
}
`

// These rules need the facts about lists of bytes, and go past a loop over the body.
func TestMessageStepRules(t *testing.T) {
	proveRules(t, messageSource, messageTests, 6)
}
