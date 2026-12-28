package found

// Two appends to one list of functions. The second one writes the place of the
// first if the list has room. The copy of the code gave each list its own.
func along(x int, fs []op) int {
	for _, f := range fs {
		x = f(x)
	}
	return x
}

func along1(x int, fs []op) int { return along(x, append(fs, adder(1000))) }

func AppendTwice(x int) int {
	fs := []op{adder(1)}
	fs = append(fs, adder(2))
	fs = append(fs, adder(3))
	a := append(fs, adder(10))
	b := append(fs, adder(20))
	return along(x, a)*2 + along(x, b)
}

func AppendInCall(x int) int {
	fs := []op{adder(1)}
	fs = append(fs, adder(2))
	fs = append(fs, adder(3))
	a := append(fs, adder(10))
	y := along1(x, fs)
	return along(x, a)*2 + y
}

func AppendMaybe(x int, c bool) int {
	fs := []op{adder(1)}
	fs = append(fs, adder(2))
	fs = append(fs, adder(3))
	a := append(fs, adder(10))
	if c {
		fs = append(fs, adder(20))
	}
	return along(x, a)*2 + along(x, fs)
}

type kit struct{ steps []op }

func AppendInFields(x int) int {
	fs := []op{adder(1)}
	fs = append(fs, adder(2))
	fs = append(fs, adder(3))
	a := kit{append(fs, adder(10))}
	b := kit{append(fs, adder(20))}
	return along(x, a.steps)*2 + along(x, b.steps)
}

func AppendToField(x int) int {
	fs := []op{adder(1)}
	fs = append(fs, adder(2))
	fs = append(fs, adder(3))
	k := kit{fs}
	a := append(k.steps, adder(10))
	b := append(fs, adder(20))
	return along(x, a)*2 + along(x, b)
}

func AppendInLoop(x int) int {
	fs := []op{adder(1)}
	fs = append(fs, adder(2))
	fs = append(fs, adder(3))
	var last, before []op
	for _, f := range []op{adder(10), adder(20)} {
		before = last
		last = append(fs, f)
	}
	return along(x, before)*2 + along(x, last)
}
