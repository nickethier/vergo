package fields

// Lexer reads one byte at a time. It keeps a string, a slice and an array
// beside its position.
type Lexer struct {
	input string
	pos   int
	stack []byte
	seen  [4]uint16
}

func (l *Lexer) Next() byte {
	if l.pos >= len(l.input) {
		return 0
	}
	c := l.input[l.pos]
	l.pos++
	return c
}

func (l *Lexer) Top() byte {
	if l.empty() {
		return 0
	}
	return l.stack[len(l.stack)-1]
}

func (l *Lexer) empty() bool { return len(l.stack) == 0 }

func (l *Lexer) Mark(kind int) uint16 {
	l.seen[kind]++
	return l.seen[kind]
}

func (l *Lexer) Reset(input string) { l.input, l.pos, l.stack = input, 0, nil }

// Label can be compared, because it has no slice.
type Label struct {
	name string
	_    [2]byte
	tag  [2]byte
}

func (a Label) Same(b Label) bool { return a == b }

func (a Label) Retag(i int, x byte) Label {
	a.tag[i] = x
	return a
}

// Buffer has a slice that can share memory with one of its arrays, as after
// Attach. A model with separate copies must not see a write to either.
type Buffer struct {
	small [8]byte
	data  []byte
	wide  [2]uint64
	in    struct{ skipped chan int }
	part  Part
}

type Part struct{ tail [2]byte }

type View struct{ data []byte }

func (b *Buffer) Attach()              { b.data = b.small[:] }
func (b *Buffer) Put(x byte)           { b.small[0] = x }
func (b *Buffer) PutTail(x byte)       { b.part.tail[1] = x }
func (b *Buffer) Clear()               { b.small = [8]byte{} }
func (b *Buffer) SetPart(p Part)       { b.part = p }
func (b *Buffer) Poke(x byte)          { b.data[0] = x }
func (b *Buffer) IsNil() bool          { return b.data == nil }
func (b *Buffer) Room() int            { return cap(b.data) }
func (b *Buffer) Trim()                { b.data = b.data[:1] }
func (b *Buffer) Push(x byte)          { b.data = append(b.data, x) }
func (b *Buffer) Widen(x uint64)       { b.wide[1] = x }
func (l *Label) Fill(v View) byte      { l.tag[0] = 1; return v.data[0] }
func (l *Label) Write(x byte)          { l.tag[0] = x }
func (b Buffer) Copied(x byte) byte    { b.small[0] = x; return b.small[0] + b.data[0] }
func (b Buffer) Overlap(x byte) []byte { b.data = b.small[:]; b.small[0] = x; return b.data }
