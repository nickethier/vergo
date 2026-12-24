package maps

// A map from the caller is shared, so a change to it would be an effect.

func Set1(m map[string]int, key string) { m[key] = 1 }

func SetThenGet(m map[string]int, key string) int { m[key] = 1; return m[key] }

func Delete(m map[string]int, key string) { delete(m, key) }

func Clear(m map[string]int) { clear(m) }

// The model cannot tell a nil map from an empty one.
func IsNil(m map[string]int) bool { return m == nil }

func Range(m map[string]int) (total int) {
	for _, v := range m {
		total += v
	}
	return total
}

func Same(m map[string]int) map[string]int { return m }

func Make(key string) map[string]int { return map[string]int{key: 1} }

type Point struct{ X, Y int }

func ByPoint(m map[Point]int, p Point) int { return m[p] }

func ByAny(m map[any]int, key string) int { return m[key] }

func Lists(m map[string][]int, key string) int { return len(m[key]) }

func Nested(m map[string]map[string]int, a, b string) int { return m[a][b] }

type Settings struct{ Env map[string]string }

func (s Settings) Dev() bool { return s.Env["DEV"] == "1" }

// The new map lost an entry before the call.
func Deleted(key string) int {
	m := map[string]int{"a": 1, "b": 2}
	delete(m, key)
	return Get(m, "a", 0)
}
