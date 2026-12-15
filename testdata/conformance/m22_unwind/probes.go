package unwind

func Cleanup(p *uint64, code uint64, fail bool) (result uint64) {
	defer func(before uint64) { *p += before }(*p)
	defer func() { *p *= 2 }()
	*p = code
	if fail {
		panic(code)
	}
	return *p
}

func Recover(p *uint64, code uint64, fail bool) (result uint64) {
	defer func() { result += *p }()
	defer func() {
		if value, ok := recover().(uint64); ok {
			result += value
			*p += 3
		}
	}()
	result = *p
	*p = 7
	if fail {
		panic(code)
	}
	return 1
}

func Nested(p *uint64) uint64 {
	defer func() { panic(uint64(3)) }()
	return 0
}
func Other(p *uint64) uint64 {
	defer func() { *p++ }()
	panic("bad")
}
