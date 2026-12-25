// Package named calls methods that change a slice, a number or a string in a
// local variable through a pointer receiver.
package named

type tags []string

func (t *tags) has(s string) bool {
	for _, x := range *t {
		if x == s {
			return true
		}
	}
	return false
}

func (t *tags) add(s string) bool {
	if t.has(s) {
		return false
	}
	*t = append(*t, s)
	return true
}

func (t *tags) addAll(ss []string) {
	for _, s := range ss {
		*t = append(*t, s)
	}
}

func (t *tags) drop(i int) { *t = append((*t)[:i], (*t)[i+1:]...) }

func Added(xs []string, a, b string) ([]string, bool, bool) {
	t := tags(xs)
	first := t.add(a)
	second := t.add(b)
	return t, first, second
}

func Dropped(xs []string, i int) ([]string, bool) {
	t := tags(xs)
	t.drop(i)
	return t, t.has("x")
}

func Stored(xs []string, a string) []string {
	var t tags
	t.add(a)
	t = append(t, "between")
	t.add(a)
	if len(xs) > 1 {
		t = nil
	}
	t.add(a)
	return t
}

type stack []int

func (s *stack) push(x int) *stack { *s = append(*s, x); return s }

func (s *stack) pop() int {
	last := len(*s) - 1
	x := (*s)[last]
	*s = (*s)[:last]
	return x
}

func Popped(xs []int, a int) ([]int, int, int) {
	s := stack(xs)
	s.push(a).push(a + 1)
	x := s.pop()
	y := s.pop()
	z := s.pop()
	return s, x - y, z
}

type level uint8

func (l *level) raise(by uint8) bool {
	old := *l
	*l += level(by)
	return *l >= old
}

func (l *level) count(xs []string) {
	n := 0
	for range xs {
		n++
	}
	*l = level(n)
}

func Raised(l, by uint8) (uint8, bool, bool) {
	x := level(l)
	first := x.raise(by)
	second := x.raise(by)
	return uint8(x), first, second
}

type flag bool

func (f *flag) flip() { *f = !*f }

func Flipped(b bool) (bool, bool) {
	f := flag(b)
	f.flip()
	once := bool(f)
	f.flip()
	return once, bool(f)
}

type text string

func (t *text) add(s string) *text { *t += text(s); return t }

func Joined(a, b string) (string, int) {
	var t text
	t.add(a).add(b)
	return string(t), len(t)
}

type book struct{ names []string }

func (b *book) note(s string) bool {
	if contains(b.names, s) {
		return false
	}
	b.names = append(b.names, s)
	return true
}

func (b *book) find(s string) int {
	for i, x := range b.names {
		if x == s {
			return i
		}
	}
	return -1
}

func (b *book) noteEach(ss []string) {
	for _, s := range ss {
		b.note(s)
	}
}

func (b *book) remove(s string) bool {
	i := b.find(s)
	if i < 0 {
		return false
	}
	b.names = append(b.names[:i], b.names[i+1:]...)
	return true
}

func newBook() *book { return &book{} }

func Kept(xs []string, a string) ([]string, bool, int) {
	b := newBook()
	b.noteEach(xs)
	b.note(a)
	removed := b.remove("x")
	return b.names, removed, b.find(a)
}

func contains(xs []string, s string) bool {
	for _, x := range xs {
		if x == s {
			return true
		}
	}
	return false
}

func Noted(xs []string, a, b string) ([]string, bool) {
	k := book{xs}
	k.note(a)
	added := k.note(b)
	return k.names, added
}

func All(xs, ys []string, a string) ([]string, bool) {
	t := tags(xs)
	t.addAll(ys)
	added := t.add(a)
	t.addAll(ys)
	return t, added
}

// Collected keeps each string once and counts the passes.
func Collected(xs []string) ([]string, uint8) {
	var t tags
	var l level
	for _, x := range xs {
		if x == "" {
			t = nil
			continue
		}
		t.add(x)
		l.raise(100)
	}
	return t, uint8(l)
}

// Folded empties a stack in a second loop.
func Folded(xs []int, a int) (int, int) {
	var s stack
	s.push(a)
	for _, x := range xs {
		s.push(x).push(1)
	}
	left, total := len(s), 0
	for len(s) > 0 {
		total = total*2 + s.pop()
	}
	return left, total
}

// Listed fills a struct with a slice in a loop.
func Listed(xs []string) ([]string, int) {
	var b book
	fresh := 0
	for _, x := range xs {
		if b.note(x) {
			fresh++
		}
		if b.remove("x") {
			fresh += 10
		}
	}
	return b.names, fresh
}
