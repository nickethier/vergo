package nested

// Methods with loops on structs with maps that the function makes.

type hub struct {
	in    map[string]map[string]int
	names map[string][]string
	sums  map[string]int
	total int
	log   []string
}

func newHub(names ...string) *hub {
	h := &hub{in: map[string]map[string]int{}, names: map[string][]string{}, sums: map[string]int{}}
	for _, n := range names {
		h.in[n] = map[string]int{}
	}
	return h
}
func (h *hub) fill(k string, n int) int {
	for i := range n & 3 {
		h.sums[k] += i
		h.log = append(h.log, k)
	}
	return len(h.log)
}
func (h *hub) join(k string, xs ...string) bool {
	for _, x := range xs {
		for _, y := range h.names[k] {
			if x == y {
				return false
			}
		}
		h.names[k] = append(h.names[k], x)
	}
	return true
}
func (h *hub) find(k, x string) int {
	for i, y := range h.names[k] {
		if x == y {
			h.total += i
			return i
		}
	}
	return -1
}
func (h *hub) spread(ks []string, w string) {
	for _, k := range ks {
		if h.in[k] == nil {
			h.in[k] = map[string]int{}
		}
		h.in[k][w]++
		h.total++
	}
}
func (h *hub) drain(k string, n int) (left int) {
	for h.sums[k] > 0 && n > 0 {
		h.sums[k]--
		n--
	}
	if h.sums[k] == 0 {
		delete(h.sums, k)
	}
	return n
}
func (h *hub) reset(ks []string) *hub {
	for _, k := range ks {
		delete(h.in, k)
		delete(h.names, k)
	}
	return h
}

func Fill(k, w string, n int) (int, int, int) {
	h := newHub(k)
	a := h.fill(k, n)
	b := h.fill(w, n+1)
	return a, b, h.sums[k]*10 + h.sums[w]
}
func Join(k, x, y string) (bool, bool, int, int) {
	h := newHub()
	a := h.join(k, x, y)
	b := h.join(x, y)
	at := h.find(k, y)
	return a, b, at, len(h.names[k])*10 + h.total
}
func Spread(k, w string, ks []string) (int, int, int) {
	h := newHub(k)
	h.spread(ks, w)
	before := len(h.in)
	h.spread([]string{k, w}, k)
	return before, h.in[k][w]*100 + h.in[w][k], h.total
}
func Drain(k, w string, n int) (int, int, bool) {
	h := newHub()
	h.sums[k] = 3
	h.sums[w] += 1
	left := h.drain(k, n&7)
	_, ok := h.sums[k]
	return left, h.sums[w], ok
}
func Reset(k, w string) (int, int, int) {
	h := newHub(k, w)
	h.in[k]["x"] = 1
	h.join(w, k)
	n := len(h.reset([]string{k}).in)
	return n, len(h.names), h.in[w]["x"]
}
func TwoHubs(k, w string, n int) (int, int) {
	a, b := newHub(k), newHub(w)
	a.fill(k, n)
	b.fill(k, n+1)
	a.spread([]string{w, w}, k)
	return a.sums[k]*100 + len(a.in), b.sums[k]*100 + len(b.in)
}
func SharedInner(k string, n int) int {
	a, b := newHub(k), newHub()
	b.in[k] = a.in[k]
	a.spread([]string{k, k}, "z")
	b.spread([]string{k}, "z")
	return a.in[k]["z"]*10 + b.in[k]["z"]
}
func SharedOuter(k string) int {
	a := newHub(k)
	b := *a
	a.spread([]string{"q", "r"}, k)
	return len(b.in)*10 + b.total
}
func Pass(k string, n int) int {
	h := newHub(k)
	for i := range n & 3 {
		h.fill(k, i)
		h.spread([]string{k, "b"}[:i&1+1], "c")
	}
	return h.sums[k]*100 + h.in["b"]["c"]*10 + h.total
}
func SliceKept(k, x string) (int, string) {
	h := newHub()
	h.join(k, "a", "b", "c")
	list := h.names[k]
	h.join(k, x)
	list[0] = "changed"
	return len(list), h.names[k][0]
}
func SliceEnd(k, x string) (string, string) {
	h := newHub()
	h.join(k, "a", "b", "c")
	one := append(h.names[k], "one")
	h.join(k, x)
	return one[3], h.names[k][len(h.names[k])-1]
}
