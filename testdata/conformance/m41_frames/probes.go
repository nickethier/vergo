package frames

func write(p, dst *uint64, n uint64) {
	defer func() { *p *= 2 }()
	*p += n
	*dst = 5
	*p++
}

func Across(p *uint64, n uint64, fail bool) (result uint64) {
	defer func() { result += *p }()
	defer func() {
		if recover() != nil {
			result += 3
			*p += 7
		}
	}()
	result = *p
	if fail {
		write(p, nil, n)
	} else {
		write(p, p, n)
	}
	return 1
}

func Uncaught(p *uint64) uint64 {
	defer func() { *p++ }()
	write(p, nil, 1)
	return 1
}

func indirect() bool { return recover() != nil }

func Indirect(p *uint64) uint64 {
	defer func() {
		if indirect() {
			*p++
		}
	}()
	write(p, nil, 1)
	return 1
}

func Recursive(p *uint64) uint64 {
	defer func() { recover() }()
	return Recursive(p)
}
