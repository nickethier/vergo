package itf

import (
	"fmt"
	"math/big"
	"strconv"
)

type Picks struct{ values map[string]any }

func newPicks(values map[string]any) Picks {
	p := Picks{values: make(map[string]any, len(values))}
	for name, value := range values {
		if option, ok := value.(Variant); ok {
			switch option.Tag {
			case "None":
				continue
			case "Some":
				value = option.Value
			}
		}
		p.values[name] = value
	}
	return p
}

func (p Picks) Has(name string) bool        { _, ok := p.Raw(name); return ok }
func (p Picks) Keys() []string              { return sortedKeys(p.values) }
func (p Picks) Raw(name string) (any, bool) { v, ok := p.values[name]; return v, ok }
func (p Picks) Reader() *PickReader         { return &PickReader{picks: p} }
func (p Picks) String() string              { return formatValue(p.values) }

// PickReader keeps the first error. Reads after an error return zero values.
type PickReader struct {
	picks Picks
	err   error
}

func (r *PickReader) Err() error { return r.err }
func (r *PickReader) Value(name string) any {
	if r.err != nil {
		return nil
	}
	v, ok := r.picks.Raw(name)
	if !ok {
		r.err = fmt.Errorf("missing pick %q", name)
	}
	return v
}

func readPick[T any](r *PickReader, name, kind string) T {
	v := r.Value(name)
	result, ok := v.(T)
	if !ok && r.err == nil {
		r.err = fmt.Errorf("pick %q: expected %s, got %s", name, kind, formatValue(v))
	}
	return result
}

func (r *PickReader) String(name string) string { return readPick[string](r, name, "string") }
func (r *PickReader) Bool(name string) bool     { return readPick[bool](r, name, "bool") }
func (r *PickReader) BigInt(name string) *big.Int {
	n := readPick[*big.Int](r, name, "integer")
	if n == nil {
		return nil
	}
	return new(big.Int).Set(n)
}

func (r *PickReader) Int(name string) int {
	n := r.Int64(name)
	if int64(int(n)) != n {
		r.err = fmt.Errorf("pick %q: int%d overflow", name, strconv.IntSize)
		return 0
	}
	return int(n)
}

func (r *PickReader) Int64(name string) int64 {
	n := readPick[*big.Int](r, name, "integer")
	if n == nil {
		return 0
	}
	if !n.IsInt64() {
		r.err = fmt.Errorf("pick %q: int64 overflow", name)
		return 0
	}
	return n.Int64()
}

func (r *PickReader) Uint64(name string) uint64 {
	n := readPick[*big.Int](r, name, "integer")
	if n == nil {
		return 0
	}
	if n.Sign() < 0 {
		r.err = fmt.Errorf("pick %q: negative integer cannot be a uint64", name)
		return 0
	}
	if !n.IsUint64() {
		r.err = fmt.Errorf("pick %q: uint64 overflow", name)
		return 0
	}
	return n.Uint64()
}
