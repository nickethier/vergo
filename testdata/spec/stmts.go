package spec

// stmt.if, stmt.switch

func IfElse(x int) int {
	if x > 0 {
		return 1
	} else if x < 0 {
		return -1
	}
	return 0
}
func Switch(x int) int {
	switch x {
	case 1, 2:
		return 10
	case 3:
		return 30
	default:
		return 0
	}
}

// stmt.for

func ForNested(x uint8) uint8 {
	for i := uint8(0); i < 2; i++ {
		for j := uint8(0); j <= i; j++ {
			x += 3
		}
	}
	return x
}
func ForBreakContinue(x uint64) uint64 {
	for i := uint8(0); i < 4; i++ {
		if i == 1 {
			continue
		}
		if i == 3 {
			break
		}
		x++
	}
	return x
}

// stmt.goto

func Goto(x uint8) uint8 {
	if x > 3 {
		goto done
	}
	x++
done:
	return x
}
func Irreducible(x uint8, a bool) uint8 {
	if a {
		goto second
	}
first:
	x++
second:
	x++
	if x < 10 {
		goto first
	}
	return x
}

// stmt.range_slice, stmt.range_string

func RangeSlice(xs []uint64) uint64 {
	var n uint64
	for _, x := range xs {
		n += x
	}
	return n
}
func RangeString(s string) int {
	n := 0
	for range s {
		n++
	}
	return n
}

// stmt.range_int

func RangeInt(n uint8) uint64 {
	var s uint64
	for i := range n {
		s += uint64(i)
	}
	return s
}

// stmt.range_map

func RangeMapBool(a, b uint8) uint8 {
	m := map[bool]uint8{false: a, true: b}
	var s uint8
	for _, v := range m {
		s += v
	}
	return s
}
func RangeMapParam(m map[bool]uint64) uint64 {
	var s uint64
	for _, v := range m {
		s += v
	}
	return s
}
func RangeMapString(m map[string]int) int {
	s := 0
	for _, v := range m {
		s += v
	}
	return s
}
func RangeMapTwice(m map[string]int) int {
	s := ""
	for a := range m {
		for b := range m {
			s = a + b
		}
	}
	return len(s)
}

// stmt.range_func

func upTo3(yield func(int) bool) {
	for i := 0; i < 3; i++ {
		if !yield(i) {
			return
		}
	}
}
func RangeFunc() int {
	s := 0
	for v := range upTo3 {
		s += v
	}
	return s
}
func RangeFuncUnknown(seq func(func(int) bool)) int {
	s := 0
	for v := range seq {
		s += v
	}
	return s
}

// stmt.go

func Go(x uint64) uint64 {
	go func() {}()
	return x
}

// stmt.select, stmt.chan_ops

func Select(x uint64) uint64 {
	c := make(chan uint64, 1)
	select {
	case c <- x:
	default:
	}
	return x
}
func Send(x uint64) {
	c := make(chan uint64, 1)
	c <- x
}
func Receive(x uint64) uint64 {
	c := make(chan uint64, 1)
	c <- x
	return <-c
}

// stmt.defer, stmt.panic, stmt.recover

func Defer(p *uint64, code uint64, fail bool) (result uint64) {
	defer func() { *p *= 2 }()
	*p = code
	if fail {
		panic(code)
	}
	return *p
}
func DeferInLoop(p *uint64, code uint64) uint64 {
	for i := uint64(0); i < code; i++ {
		defer func() { *p++ }()
	}
	return *p
}
func Panic(x uint64) uint64 {
	if x == 0 {
		panic("zero")
	}
	return 10 / x
}
func PanicValue(x int) int {
	if x < 0 {
		panic(x)
	}
	return x
}
func Recover(p *uint64, code uint64, fail bool) (result uint64) {
	defer func() {
		if value, ok := recover().(uint64); ok {
			result += value
		}
	}()
	result = *p
	if fail {
		panic(code)
	}
	return 1
}
func RecoverOutsideRoot(x uint64) (r uint64) {
	defer func() {
		if recover() != nil {
			r = 0
		}
	}()
	return 10 / x
}
