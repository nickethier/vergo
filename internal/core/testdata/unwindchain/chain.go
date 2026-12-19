package unwindchain

func write(p, dst *uint64, code uint64, stop bool) {
	defer func(before uint64) { *p = *p*2 + before }(*p)
	*p += 3
	if stop {
		panic(code)
	}
	*dst = 7
}

// No local recovery block. A panic passes through to the next frame.
func forward(p, dst *uint64, code uint64, stop bool) {
	write(p, dst, code, stop)
	*p += 11
}

func middle(p *uint64, code uint64, stop, fault bool) {
	defer func() { *p *= 3 }()
	if fault {
		forward(p, nil, code, stop)
	} else {
		forward(p, p, code, stop)
	}
}

// Both deferred calls access the same named result. The first freezes
// the original value and also reads the cell after the second defer.
func Chain(p *uint64, code uint64, stop, fault bool) (result uint64) {
	defer func(saved uint64) { result += saved + *p }(*p)
	defer func() {
		v := recover()
		if v != nil {
			*p++
			if n, ok := v.(uint64); ok {
				result += n + 5
			}
		}
	}()
	result = 13
	middle(p, code, stop, fault)
	return 1
}
