package x

type P_h struct{ A, B int }
type Tb_h struct{ Name string; Xs []int; In P_h; Arr [2]P_h }

var g1_h = [3]int{1, 2, 3}
func genw_h[T any](x T) T { g1_h[0] = 9; return x }
var g2_h = [3]int{1, 2, 3}
type G_h[T any] struct{ x T }
func (g *G_h[T]) W() { g2_h[1]++ }
var g3_h = 5
var hook_h = func() int { g3_h++; return g3_h }
var g4_h = []int{1, 2, 3}
var g5_h = []int{1, 2, 3}
var g6_h = []Tb_h{{Name: "a", Xs: []int{1, 2}}, {Name: "b", In: P_h{3, 4}, Arr: [2]P_h{1: {5, 6}}}, {}}
var g7_h = map[string]Tb_h{"x": {Xs: []int{7}}, "": {In: P_h{1, 2}}}
var g8_h = [...]string{2: "c", 0: "a"}
var g9_h = map[int8]int{-1: 1, 127: 2}
func H15(i int) int { return g9_h[int8(i)]*10 + len(g9_h) }
var ga_h = map[P_h]int{{1, 2}: 3, {}: 4}
var gb_h = map[string][]string{"a": {"x", "y"}, "b": {}, "c": nil}
func H17(k string) (int, bool, bool) { v, ok := gb_h[k]; return len(v), ok, v == nil }
var gc_h, gd_h = 1, gc2_h + 1
var gc2_h = gc_h + 1
var ge_h = [2][2]int{{1, 2}, {3, 4}}
var gf_h = &P_h{4, 5}
var gg_h []int
func H24(i int) int { if gg_h == nil { return i }; return gg_h[0] }
var gh_h = []*P_h{{1, 2}, nil, gf_h}
var gi_h = []byte("abc")
var gj_h = "héllo"
var gk_h = [4]uint8{250, 251}
type E_h uint8
var names_h = map[E_h]string{0: "zero", 1: "one"}
func (e E_h) String() string { if s, ok := names_h[e]; ok { return s }; return "?" }
var gl_h = struct{ A, B int; S []P_h }{1, 2, []P_h{{3, 4}}}
const big_h = 1 << 31 - 1
var gm_h = []int{big_h, -big_h - 1}
var gn_h = [3]bool{true, false, true}
