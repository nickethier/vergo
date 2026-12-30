// Package lentables reads slices of package variables that other functions
// return, store and pass on.
package lentables

import (
	"bytes"
	"strings"

	"github.com/nickethier/vergo/internal/hunt/testdata/lentables/ends"
)

// Writes to a slice from another package, through every name.

func WriteOther(n byte) (byte, byte) {
	x := ends.None()
	x[0] = n
	return x[0], ends.None()[0]
}

func WriteEnd(key []byte, n byte) string {
	x := ends.End(key)
	if len(x) > 0 {
		x[0] = n
	}
	return string(ends.End([]byte{255}))
}

func AppendCut(n byte) (string, string) {
	x := append(ends.None()[:1], n)
	return string(x), string(ends.None())
}

func AppendCutStep(n int) (int, int) {
	x := append(ends.Steps(9)[:1], n)
	return x[1], ends.Steps(9)[1]
}

func AppendFull(n byte) (string, string) {
	x := append(ends.None(), n)
	x[0] = n
	return string(x), string(ends.None())
}

func AppendMaybe(key []byte, more []byte) (string, string) {
	x := append(ends.End(key), more...)
	return string(x), string(ends.None())
}

func AppendTwice(n byte) (string, string) {
	x := ends.None()
	a := append(x, n)
	b := append(x, n+1)
	return string(a), string(b)
}

func WriteField(n byte) (byte, byte) {
	r := ends.All(3)
	r.From[1] = n
	return r.To[0], ends.None()[1]
}

func SetField(n byte) (string, string) {
	r := ends.All(3)
	r.From = []byte{n}
	r.From[0]++
	return string(r.From), string(r.To)
}

func CopyInto(b []byte) string {
	copy(ends.None(), b)
	return string(ends.None())
}

func Swap() (string, string) {
	x := ends.None()
	x[0], x[1] = x[1], x[0]
	return string(x), string(ends.None())
}

func add(x []byte, n byte) []byte { x[0] += n; return x }

func Helper(n byte) (string, string) {
	return string(add(ends.None(), n)), string(ends.None())
}

func InMap(k string, n byte) (string, string) {
	m := map[string][]byte{"a": ends.None()}
	m[k] = append(m[k], n)
	return string(m["a"]), string(ends.None())
}

func InMapCut(n byte) (string, string) {
	m := map[string][]byte{"a": ends.None()[:1]}
	m["a"] = append(m["a"], n)
	return string(m["a"]), string(ends.None())
}

func InList(n byte) (string, string) {
	xs := [][]byte{ends.None()[:1], {n}}
	xs[0] = append(xs[0], n)
	return string(xs[0]), string(ends.None())
}

func Loop(n int) (int, int) {
	x := ends.Steps(9)
	for i := range x {
		x[i] += n
	}
	return x[0], ends.Steps(9)[0]
}

func LoopKeep(keys [][]byte) string {
	last := ends.None()
	for _, k := range keys {
		last = ends.End(k)
	}
	return string(last)
}

func LoopAppend(xs []byte) (string, string) {
	out := ends.None()[:1]
	for _, x := range xs {
		out = append(out, x)
	}
	return string(out), string(ends.None())
}

// Only reads.

func Read(key string) string { return string(ends.End([]byte(key))) }

func Compare(a, b string) (bool, int) {
	x, y := ends.End([]byte(a)), ends.End([]byte(b))
	return bytes.Equal(x, y), bytes.Compare(x, y)
}

func Lengths(n int) (int, int, bool) {
	x := ends.Steps(n)
	return len(x), x[len(x)-1], x == nil
}

func Index(n, i int) int { return ends.Steps(n)[i] }

func Text(i int) string { return strings.Join(ends.Words(), "-") + ends.Words()[i] }

func Sum(n int) int {
	t := 0
	for i, x := range ends.Steps(n) {
		t += i * x
	}
	return t
}

func Fields(n int) (string, string, int, bool) {
	r := ends.All(n)
	return string(r.From), string(r.To), r.Limit, r.From == nil
}

func Copied(n byte) (string, string) {
	x := append([]byte(nil), ends.None()...)
	x[0] = n
	return string(x), string(ends.None())
}

func Chosen(b bool, key []byte) string {
	x := ends.None()
	if b {
		x = key
	}
	return string(x) + string(x[:1])
}
