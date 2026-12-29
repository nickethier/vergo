package registries

// Overwritten appends twice to one list. The second append can write the place of
// the first one.
func Overwritten(x int) int {
	fs := []op{add(1)}
	fs = append(fs, add(2))
	fs = append(fs, add(3))
	a := append(fs, add(10))
	b := append(fs, add(20))
	return run(x, a)*2 + run(x, b)
}

// Grows has a list of a length that only a run can tell.
func Grows(x, n int) int {
	var fs []op
	for i := range n {
		fs = append(fs, add(i))
	}
	return run(x, fs)
}

// Renamed gives a map of functions a second name and writes it.
func Renamed(name string, x int) int {
	m := map[string]op{"a": double}
	same := m
	same["b"] = add(1)
	return m[name](x)
}

var changed = []op{double}

// Install changes a package variable.
func Install(n int) { changed[0] = add(n) }

// Changed calls what another function can replace.
func Changed(x int) int { return changed[0](x) }

func keep(c *chain) int { return len(c.steps) }

// Lent passes a struct with functions to another function.
func Lent(x int) int {
	c := &chain{}
	c.use(after(1))
	return keep(c) + c.wrap(double)(x)
}
