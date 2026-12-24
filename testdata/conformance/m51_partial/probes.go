package partial

// Limiter has fields that Vergo cannot model beside those that it can.
type Limiter struct {
	names  map[string]uint64
	max    uint64
	used   uint64
	onFull func()
	last   *uint64
}

func (l *Limiter) Allow(n uint64) bool {
	if l.used > l.max || n > l.max-l.used {
		return false
	}
	l.used += n
	return true
}

func (l *Limiter) Free() uint64 { return l.max - l.used }

func (l *Limiter) Note(name string) { l.names[name]++ }

// Pool holds two limiters by value.
type Pool struct {
	spare Limiter
	main  Limiter
	wake  chan struct{}
}

// Spare is a plain function that takes such a struct.
func Spare(l Limiter) uint64 {
	if l.used > l.max {
		return 0
	}
	return l.max - l.used
}

// Keeps is a rule. It builds a struct, and holds for every input.
func Keeps(max, used, n uint64) bool {
	if used > max {
		return true
	}
	l := Limiter{max: max, used: used}
	ok := l.Allow(n)
	return l.used <= l.max && ok == (n <= max-used)
}

// Twice changes its own copy of the struct, not the caller's.
func Twice(l Limiter, n uint64) (uint64, bool) {
	before := l
	l.Allow(n)
	ok := l.Allow(n)
	return l.used - before.used, ok
}

// Share takes from the main limiter first. It copies structs inside a struct.
func Share(p Pool, n uint64) uint64 {
	l := p.main
	if !l.Allow(n) {
		l = p.spare
		if !l.Allow(n) {
			return 0
		}
	}
	return Spare(l)
}

// Zero needs no model for the struct's other fields either.
func Zero(l Limiter, n uint64) bool {
	l = Limiter{}
	return l.Allow(n)
}

type Alias Limiter

var saved Limiter

func Names(l Limiter) int              { return len(l.names) }
func Named(n uint64) bool              { l := Limiter{max: n, names: map[string]uint64{}}; return l.Allow(n) }
func Notes(l Limiter) uint64           { l.Note("a"); return l.used }
func Last(l Limiter) uint64            { return *l.last }
func Full(l Limiter) uint64            { l.onFull(); return l.used }
func Give(l Limiter, n uint64) Limiter { l.Allow(n); return l }
func Boxed(l Limiter) bool             { var x any = l; return x != nil }
func Converted(l Limiter) uint64       { return Alias(l).used }
func Saved(l Limiter) uint64           { saved = l; return l.used }
func Waits(p Pool) uint64              { return p.main.used + uint64(len(p.wake)) }
func Indirect(p Pool) int              { return Names(p.main) }
func Made(max uint64) uint64           { l := Make(max); return l.Free() }
func Make(max uint64) Limiter          { return Limiter{max: max} }
func (l Limiter) Room(p Pool) uint64   { return p.main.max - l.used }
