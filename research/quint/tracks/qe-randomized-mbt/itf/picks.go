package itf

import (
	"encoding/json"
	"fmt"
	"math/big"
	"strconv"
)

// Picks holds the nondet values chosen by the action of one step.
// Pick names are global to a Quint module, so pick names should be unique per action.
type Picks map[string]any

// Reader returns a typed accessor that remembers the first error so drivers do
// not need an error check after every pick.
func (p Picks) Reader() *PickReader { return &PickReader{p: p} }

// PickReader extracts typed picks. After the first failure all getters return
// zero values and Err reports the failure.
type PickReader struct {
	p   Picks
	err error
}

func (r *PickReader) Err() error { return r.err }

func (r *PickReader) fail(name, want string, got any, ok bool) {
	if r.err != nil {
		return
	}
	if !ok {
		r.err = fmt.Errorf("pick %q: not chosen by this action (have %v)", name, r.p)
		return
	}
	r.err = fmt.Errorf("pick %q: want %s, got %T %v", name, want, got, got)
}

func (r *PickReader) String(name string) string {
	v, ok := r.p[name]
	s, isString := v.(string)
	if !ok || !isString {
		r.fail(name, "string", v, ok)
	}
	return s
}

func (r *PickReader) Bool(name string) bool {
	v, ok := r.p[name]
	b, isBool := v.(bool)
	if !ok || !isBool {
		r.fail(name, "bool", v, ok)
	}
	return b
}

// Uint64 reads a non-negative integer pick that fits in uint64 (ITF #bigint is exact).
func (r *PickReader) Uint64(name string) uint64 {
	v, ok := r.p[name]
	n, isNum := v.(json.Number)
	if !ok || !isNum {
		r.fail(name, "integer", v, ok)
		return 0
	}
	u, err := strconv.ParseUint(n.String(), 10, 64)
	if err != nil {
		r.fail(name, "uint64", n.String(), true)
	}
	return u
}

// Int reads an integer pick that fits in int.
func (r *PickReader) Int(name string) int {
	v, ok := r.p[name]
	n, isNum := v.(json.Number)
	if !ok || !isNum {
		r.fail(name, "integer", v, ok)
		return 0
	}
	i, err := strconv.Atoi(n.String())
	if err != nil {
		r.fail(name, "int", n.String(), true)
	}
	return i
}

// BigInt reads an arbitrary-precision integer pick.
func (r *PickReader) BigInt(name string) *big.Int {
	v, ok := r.p[name]
	n, isNum := v.(json.Number)
	if !ok || !isNum {
		r.fail(name, "integer", v, ok)
		return new(big.Int)
	}
	b, _ := new(big.Int).SetString(n.String(), 10)
	return b
}
