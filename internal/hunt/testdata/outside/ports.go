package outside

// Calls to outside code in iterators, stored functions and loops over maps, see
// milestone 116.

import (
	"fmt"
	"iter"
	"maps"
	"slices"
	"strings"
)

type port interface {
	Num() int
	Names() []string
	Ints() []int
	Get(k string) (int, error)
	Next() port
	All() []port
}

func PortLoop(d port) int { // map made here, the call in the loop is seen in any order
	m := map[string]int{"a": 1, "b": 2}
	n := 0
	for _, v := range m {
		n += v * d.Num()
	}
	return n
}
func PortLoopGet(d port) int {
	m := map[string]int{"a": 1, "b": 2}
	n := 0
	for k := range m {
		x, err := d.Get(k)
		if err == nil {
			n += x
		}
	}
	return n
}
func PortBefore(d port) int {
	m := map[string]int{"a": 1, "b": 2}
	x, n := d.Num(), 0
	for _, v := range m {
		n += v * x
	}
	return n
}
func PortFilled(d port) int {
	m := map[string]int{}
	for i, name := range d.Names() {
		m[name] = i
	}
	n := 0
	for k, v := range m {
		n += v + len(k)
	}
	return n
}
func portInts(d port) iter.Seq[int] {
	return func(yield func(int) bool) {
		for _, x := range d.Ints() {
			if !yield(x) {
				return
			}
		}
	}
}
func PortIter(d port) int {
	n := 0
	for x := range portInts(d) {
		if x == 2 {
			break
		}
		n = n*3 + x + d.Num()
	}
	return n
}
func PortChain(d port) portSum {
	var r portSum
	for x := range ports(d) {
		r.N = r.N*2 + x.Num()
		r.C++
	}
	return r
}

type portSum struct{ N, C int }

func ports(d port) iter.Seq[port] {
	return func(yield func(port) bool) {
		for i := 0; i < 3 && d != nil; i++ {
			if !yield(d) {
				return
			}
			d = d.Next()
		}
	}
}
func PortValues(d port) int {
	n := 0
	for i, x := range slices.All(d.Ints()) {
		n += i * x
	}
	for x := range slices.Values(d.Ints()) {
		n -= x
	}
	return n
}
func PortSorted(d port) string {
	m := map[string]bool{}
	for _, name := range d.Names() {
		m[name] = true
	}
	return strings.Join(slices.Sorted(maps.Keys(m)), ",")
}

type portOption struct {
	apply func(int) int
	N     int
}

func PortOpts(d port, a int) int {
	x := d.Num()
	os := []portOption{{func(v int) int { return v + x }, 1}, {nil, 2}, {func(v int) int { return v * d.Num() }, 3}}
	for _, o := range os {
		if o.apply != nil {
			a = o.apply(a) + o.N
		}
	}
	return a
}
func PortPad(d port) string {
	s := ""
	for x := range portInts(d) {
		s += fmt.Sprintf("%04d|%-3d", x, x)
	}
	return s
}
func PortPadMap(a, b int) int {
	m := map[int]string{a: fmt.Sprintf("%03d", a), b: fmt.Sprintf("%5d", b)}
	n := 0
	for _, s := range m {
		n += len(s)
	}
	return n
}
func PortLate(d port) int {
	add := func(m map[string]int, k string) { m[k] += d.Num() }
	m := map[string]int{}
	for _, k := range d.Names() {
		add(m, k)
	}
	return m["a"]*10 + len(m)
}
func PortSplit(d port) int {
	n := 0
	for _, name := range d.Names() {
		for part := range strings.SplitSeq(name, ",") {
			n = n*2 + len(part)
		}
	}
	return n
}
