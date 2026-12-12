package main

import (
	f "example.org/goleanspike"
	"fmt"
)

func divPanics() (ok bool) {
	defer func() { ok = recover() != nil }()
	f.Quot(1, 0)
	return
}

func main() {
	m := ^uint64(0)
	r, w, p := f.Fits(1, 1, 0), f.Fits(256, 0, 1), divPanics()
	good, bad := f.Fits(100, 90, m), f.FitsWrap(100, 90, m)
	s := f.Sum8(24)
	fmt.Printf("reverse=%v width=%v divisionPanic=%v fits=%v wrap=%v sum24=%d\n", r, w, p, good, bad, s)
	if !r || !w || !p || good || !bad || s != 20 {
		panic("Go disagreed with the expected witness vector")
	}
}
