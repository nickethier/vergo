package x

type C_f struct{ M map[string]int; N int }

func (c *C_f) Take(m map[string]int)     { c.M = m }
func (c *C_f) TakeN(m map[string]int, n int) int { c.M = m; c.N = n; return n }
func (c *C_f) Get(k string) int          { return c.M[k] }
func (c C_f) With(m map[string]int) C_f    { c.M = m; return c }
func New_f(m map[string]int) *C_f          { return &C_f{M: m} }
func NewV_f(m map[string]int) C_f          { return C_f{M: m} }
func take_f(c *C_f, m map[string]int)      { c.M = m }
func same_f(m map[string]int) map[string]int { return m }
func pick_f(m map[string]int, b bool) map[string]int { if b { return m }; return nil }

func F08(a int, k string) int { m := map[string]int{k: a}; c := New_f(m); d := *c; m = map[string]int{}; m[k] = 5; return d.M[k] + c.M[k]*10 }
func F14(xs []string) int { m := map[string]int{}; p := m; for i, x := range xs { p = m; m = map[string]int{x: i}; m["b"] = 3 }; return len(p)*10 + len(m) }
func F19(a, b string) int { m := map[string]int{a: 1}; v, ok := m[b]; m[b] = 7; w, ok2 := m[b]; if ok == ok2 { return v*10 + w }; return v - w }

type P_f struct{ A, B int }

func F22(xs []int) (n int) { m := map[int][]int{}; for i, x := range xs { m[x] = append(m[x], i) }; for _, x := range xs { n = n*3 + len(m[x]) + m[x][0] }; return }
func F23(xs []int) (n int) { m := map[int][]int{}; var last []int; for i, x := range xs { last = m[x]; m[x] = append(m[x], i) }; return len(last)*10 + len(m) }
func F27(xs []int, a, b int) []int { m := map[int][]int{}; y := []int{1, 2}; m[a] = y; m[b] = y; m[a] = append(m[a], 3); m[b] = append(m[b], 4); return m[a] }
func F31(xs []int, a int) int { m := map[int]uint8{}; for _, x := range xs { m[x] += 100 }; return int(m[a]) }
func F33(xs []int, a int) int { n := 0; for i := range 4 { m := map[int]uint8{}; m[i]++; if i > 1 { m[a] = 5 }; n += int(m[a]) }; return n }
