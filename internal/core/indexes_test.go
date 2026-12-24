package core_test

import (
	"math"
	"reflect"
	"testing"

	"github.com/nickethier/vergo/internal/core/testdata/indexes"
)

// Compare compiled Go, the evaluator and both Lean definitions for indexes of
// every integer type. A large or negative index panics instead of wrapping.
func TestIndexTypes(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	functions := map[string]any{
		"Int8": indexes.Int8, "Int16": indexes.Int16, "Int32": indexes.Int32, "Int64": indexes.Int64,
		"Uint8": indexes.Uint8, "Uint16": indexes.Uint16, "Uint32": indexes.Uint32, "Uint64": indexes.Uint64,
		"Word": indexes.Word, "Reader.Next": indexes.Reader.Next, "Count": indexes.Count,
		"Uint": indexes.Uint, "After": indexes.After, "Made": indexes.Made,
	}
	compareFunctions(t, "./testdata/indexes", functions, func(typ reflect.Type) any {
		switch typ {
		case reflect.TypeFor[int8]():
			return []int8{-1, 0, 2, 127}
		case reflect.TypeFor[int16]():
			return []int16{-1, 0, 2, math.MaxInt16}
		case reflect.TypeFor[int32]():
			return []int32{math.MinInt32, -1, 0, 2, math.MaxInt32}
		case reflect.TypeFor[int64]():
			// The low 32 bits of the last ones are a valid index.
			return []int64{math.MinInt64, -1, 0, 2, math.MaxInt64, 1 << 32, 1<<40 + 1, -1<<32 + 1}
		case reflect.TypeFor[uint8]():
			return []uint8{0, 2, 255}
		case reflect.TypeFor[uint16]():
			return []uint16{0, 2, 3, math.MaxUint16}
		case reflect.TypeFor[uint32]():
			return []uint32{0, 2, 1 << 31, math.MaxUint32}
		case reflect.TypeFor[uint64]():
			return []uint64{0, 2, 64, 1 << 31, 1 << 32, 1<<38 + 64, 1 << 63, math.MaxUint64}
		case reflect.TypeFor[uint]():
			return []uint{0, 2, 1 << 31, math.MaxUint32}
		case reflect.TypeFor[string]():
			return []string{"", "ab\xff"}
		case reflect.TypeFor[[]byte]():
			return [][]byte{nil, {7, 8, 255}}
		case reflect.TypeFor[[]int]():
			return [][]int{nil, {1, -5, 9}}
		case reflect.TypeFor[[]string]():
			return [][]string{nil, {"a", "", "b"}}
		case reflect.TypeFor[[]uint64]():
			return [][]uint64{nil, {4, 1 << 63, 6}}
		case reflect.TypeFor[[3]uint16]():
			return [][3]uint16{{1, 2, 65535}}
		}
		return []indexes.Reader{{}, {Data: []byte{4, 5}, Pos: 1}, {Data: []byte{4}, Pos: -1}, {Data: []byte{4, 5}, Pos: 1 << 32}}
	})
}
