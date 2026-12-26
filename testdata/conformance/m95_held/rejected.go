package held

// Shared reads the changed word through a copy of the struct.
func Shared(i uint64) uint64 {
	s := NewSet(1)
	c := *s
	s.Add(i)
	return c.words[0]
}

// Snapshot reads it through the slice that the struct was made from.
func Snapshot(i uint64) uint64 {
	words := make([]uint64, 1)
	s := &Set{words: words}
	s.Add(i)
	return words[0]
}

// Tail reads it through a part of the slice.
func Tail(i uint64) uint64 {
	s := NewSet(2)
	last := s.words[1:]
	s.Add(i)
	return last[0]
}

func (s *Set) set(v uint64) []uint64 {
	s.words[0] = v
	return s.words
}

// Returned reads it through a slice that a method returned before.
func Returned(v uint64) uint64 {
	s := NewSet(1)
	words := s.set(v)
	s.Add(1)
	return words[0]
}

func (s *Set) copied(from Set) uint64 {
	s.words[0] = 1
	return from.words[0]
}

// Twice gives a method the same slice twice.
func Twice() uint64 {
	s := NewSet(1)
	return s.copied(*s)
}

func change(s Set) { s.Add(0) }

// Through changes a copy of the struct, which has the same words.
func Through() uint64 {
	s := NewSet(1)
	change(*s)
	return s.words[0]
}

// Address reads it through the address of an element of another slice.
func Address(i uint64) uint64 {
	words := make([]uint64, 1)
	s := &Set{words: words}
	p := &words[0]
	s.words[0] = i
	return *p
}

// Caller changes a slice of its caller through a new struct.
func Caller(words []uint64) uint64 {
	s := Set{words: words}
	s.words[0] = 1
	return s.words[0] + words[0]
}

// Value changes the words of its caller's struct.
func Value(s Set) uint64 {
	s.words[0] = 1
	return s.words[0]
}

// Replaced writes to the old words.
func (s *Set) Replaced() {
	p := &s.words[0]
	s.words = []uint64{1, 2}
	*p = 3
}

// Grown writes to the words from before the append, which may be the same.
func (s *Set) Grown() {
	p := &s.words[0]
	s.words = append(s.words, 1)
	*p = 3
}

// Boxed changes a word after an interface holds the words.
func (s *Set) Boxed(i uint64) uint64 {
	var v any = s.words
	s.words[0] = i
	return v.([]uint64)[0]
}

// Bound changes a word after a function holds a copy of the struct.
func Bound(i uint64) bool {
	s := Set{words: make([]uint64, 1)}
	has := Set.first
	f := func() uint64 { return has(s) }
	g := s.first
	s.words[0] = i
	return f() == g()
}

func (s Set) first() uint64 { return s.words[0] }
