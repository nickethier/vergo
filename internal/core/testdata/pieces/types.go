package pieces

// strings.FieldsFunc declares a type of its own in the function. Such types can
// have the same name in different functions, and in different blocks of one.

func pairs(n int) int {
	type span struct{ start, end int }
	var spans []span
	for i := range 3 {
		spans = append(spans, span{i, n})
	}
	return 10*spans[2].start + spans[2].end
}

func names(n int) int {
	type span struct {
		end   string
		start int
	}
	spans := []span{{"xy", n}}
	return len(spans[0].end) + spans[0].start
}

func SameNames(n int) int {
	type span struct{ n int }
	outer := span{n}
	if n > 0 {
		type span struct{ m, n int }
		inner := span{7, 2}
		return pairs(n) + 100*names(n) + 1000*inner.n + 10000*outer.n
	}
	return outer.n
}
