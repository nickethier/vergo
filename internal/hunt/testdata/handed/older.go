package handed

// A pointer can be older than the memory that code from outside gets, and still
// lead there through what it points to.
type parcel struct {
	ID   int
	Name string
	Tags []string
}
type carrier interface {
	Save(xs []int) error
	Ptr(r *parcel) error
	Rows(rs []parcel) error
}

func (r *parcel) c3(s carrier) (int, string) {
	if r == nil {
		return 0, ""
	}
	t := &parcel{ID: r.ID + 1, Name: r.Name}
	if s.Ptr(t) != nil {
		return -1, r.Name
	}
	return r.ID, r.Name
}
func ptrCopy(s carrier, r *parcel) error { return s.Ptr(&parcel{ID: r.ID, Name: r.Name}) }
func (r *parcel) c4(s carrier) (int, string) {
	if r == nil {
		return 0, ""
	}
	_ = ptrCopy(s, r)
	return r.ID, r.Name
}
func tagCopy(s carrier, r *parcel) error { return s.Ptr(&parcel{ID: r.ID, Tags: r.Tags}) }
func (r *parcel) c5(s carrier) (int, int) {
	if r == nil {
		return 0, 0
	}
	_ = tagCopy(s, r)
	return r.ID, len(r.Tags)
}
func (r *parcel) c6(s carrier) (int, string) {
	if r == nil || len(r.Tags) == 0 {
		return 0, ""
	}
	_ = tagCopy(s, r)
	return r.ID, r.Tags[0]
}
func (r *parcel) c7(s carrier, n int) (k int) {
	for i := 0; i < n && i < 4; i++ {
		old := r
		if old == nil {
			return
		}
		r = &parcel{ID: old.ID + i}
		if ptrCopy(s, r) != nil {
			k += r.ID
		}
		if i == 2 {
			_ = s.Ptr(r)
			k += old.ID
		}
	}
	return
}
func (r *parcel) c8(s carrier) int {
	if r == nil {
		return 0
	}
	t := r
	if r.ID > 3 {
		t = &parcel{ID: 4}
	}
	_ = s.Ptr(t)
	return r.ID
}
func (r *parcel) c9(s carrier) int {
	if r == nil {
		return 0
	}
	t := &parcel{ID: 4}
	_ = s.Ptr(t)
	if r.ID > 3 {
		r = t
	}
	return r.ID
}
func sendSelf(s carrier, r *parcel) int {
	if r.ID > 2 {
		return 1
	}
	if s.Ptr(r) != nil {
		return 2
	}
	return 3
}
func (r *parcel) d1(s carrier) int {
	if r == nil {
		return 0
	}
	n := sendSelf(s, r)
	return n + r.ID
}
func copies(s carrier, r *parcel, own bool) {
	t := &parcel{ID: r.ID}
	if own {
		t = r
	}
	_ = s.Ptr(t)
}
func (r *parcel) d2(s carrier) int {
	if r == nil {
		return 0
	}
	copies(s, r, r.ID > 2)
	return r.ID
}
func (r *parcel) d3(s carrier) string {
	if r == nil {
		return ""
	}
	rs := []parcel{*r}
	_ = s.Rows(rs)
	return r.Name
}
func (r *parcel) d4(s carrier) string {
	if r == nil || len(r.Tags) == 0 {
		return ""
	}
	rs := []parcel{*r}
	_ = s.Rows(rs)
	return r.Tags[0]
}
func (r *parcel) d5(s carrier) int {
	if r == nil {
		return 0
	}
	n := 0
	for i := range 3 {
		n += r.ID
		_ = ptrCopy(s, r)
		if i == 1 {
			n += 5
		}
	}
	return n
}
func C3(s carrier, r parcel) (int, string) { q := &parcel{r.ID, r.Name, r.Tags}; return q.c3(s) }
func C3N(s carrier, n0 int) (int, string) {
	var q *parcel
	if n0 > 1 {
		q = &parcel{n0, "a", nil}
	}
	return q.c3(s)
}
func C4(s carrier, r parcel) (int, string) { q := &parcel{r.ID, r.Name, r.Tags}; return q.c4(s) }
func C4N(s carrier, n0 int) (int, string) {
	var q *parcel
	if n0 > 1 {
		q = &parcel{n0, "a", nil}
	}
	return q.c4(s)
}
func C5(s carrier, r parcel) (int, int) { q := &parcel{r.ID, r.Name, r.Tags}; return q.c5(s) }
func C5N(s carrier, n0 int) (int, int) {
	var q *parcel
	if n0 > 1 {
		q = &parcel{n0, "a", nil}
	}
	return q.c5(s)
}
func C6(s carrier, r parcel) (int, string) { q := &parcel{r.ID, r.Name, r.Tags}; return q.c6(s) }
func C6N(s carrier, n0 int) (int, string) {
	var q *parcel
	if n0 > 1 {
		q = &parcel{n0, "a", nil}
	}
	return q.c6(s)
}
func C7(s carrier, r parcel, n int) (k int) { q := &parcel{r.ID, r.Name, r.Tags}; return q.c7(s, n) }
func C7N(s carrier, n0 int, n int) (k int) {
	var q *parcel
	if n0 > 1 {
		q = &parcel{n0, "a", nil}
	}
	return q.c7(s, n)
}
func C8(s carrier, r parcel) int { q := &parcel{r.ID, r.Name, r.Tags}; return q.c8(s) }
func C8N(s carrier, n0 int) int {
	var q *parcel
	if n0 > 1 {
		q = &parcel{n0, "a", nil}
	}
	return q.c8(s)
}
func C9(s carrier, r parcel) int { q := &parcel{r.ID, r.Name, r.Tags}; return q.c9(s) }
func C9N(s carrier, n0 int) int {
	var q *parcel
	if n0 > 1 {
		q = &parcel{n0, "a", nil}
	}
	return q.c9(s)
}
func D1(s carrier, r parcel) int { q := &parcel{r.ID, r.Name, r.Tags}; return q.d1(s) }
func D1N(s carrier, n0 int) int {
	var q *parcel
	if n0 > 1 {
		q = &parcel{n0, "a", nil}
	}
	return q.d1(s)
}
func D2(s carrier, r parcel) int { q := &parcel{r.ID, r.Name, r.Tags}; return q.d2(s) }
func D2N(s carrier, n0 int) int {
	var q *parcel
	if n0 > 1 {
		q = &parcel{n0, "a", nil}
	}
	return q.d2(s)
}
func D3(s carrier, r parcel) string { q := &parcel{r.ID, r.Name, r.Tags}; return q.d3(s) }
func D3N(s carrier, n0 int) string {
	var q *parcel
	if n0 > 1 {
		q = &parcel{n0, "a", nil}
	}
	return q.d3(s)
}
func D4(s carrier, r parcel) string { q := &parcel{r.ID, r.Name, r.Tags}; return q.d4(s) }
func D4N(s carrier, n0 int) string {
	var q *parcel
	if n0 > 1 {
		q = &parcel{n0, "a", nil}
	}
	return q.d4(s)
}
func D5(s carrier, r parcel) int { q := &parcel{r.ID, r.Name, r.Tags}; return q.d5(s) }
func D5N(s carrier, n0 int) int {
	var q *parcel
	if n0 > 1 {
		q = &parcel{n0, "a", nil}
	}
	return q.d5(s)
}

type box struct{ Xs []int }
type taker interface {
	Save(xs []int) error
	Ptr(r *parcel) error
	Get() *box
	Map(m map[string]int) error
	Boxed(b *box) error
	List(rs []*parcel) error
}

func sumBox(b *box) (n int) {
	for _, x := range b.Xs {
		n += x
	}
	return
}
func A1(s taker, a int) int { b := &box{}; xs := []int{a}; b.Xs = xs; _ = s.Save(xs); return sumBox(b) }
func A2(s taker, a int) int { b := &box{}; xs := []int{a}; b.Xs = xs; _ = s.Save(xs); return b.Xs[0] }
func A3(s taker, b *box, a int) int {
	if b == nil {
		return 0
	}
	xs := []int{a}
	c := *b
	c.Xs = xs
	_ = s.Save(xs)
	return c.Xs[0]
}
func A4(s taker, a int) int {
	b := s.Get()
	if b == nil {
		return 0
	}
	xs := []int{a}
	b.Xs = xs
	_ = s.Save(xs)
	return b.Xs[0]
}
func A5(s taker, a int) (n int) {
	m := map[string]*parcel{}
	r := &parcel{ID: a}
	m["a"] = r
	_ = s.Ptr(r)
	for _, x := range m {
		n += x.ID
	}
	return n
}
func A6(s taker, a int) (n int) {
	m := map[string]*parcel{}
	r := &parcel{ID: a}
	m["a"] = r
	_ = s.Ptr(r)
	return m["a"].ID
}
func A7(s taker, a int) (n int) {
	rs := make([]*parcel, 1)
	r := &parcel{ID: a}
	rs[0] = r
	_ = s.Ptr(r)
	return rs[0].ID
}
func A8(s taker, a int) (n int) {
	rs := make([]*parcel, 1)
	r := &parcel{ID: a}
	rs[0] = r
	_ = s.Ptr(r)
	for _, r := range rs {
		n += r.ID
	}
	return
}
func A9(s taker, a int) (n int) {
	ls := make([][]int, 1)
	r := []int{a}
	ls[0] = r
	_ = s.Save(r)
	for _, r := range ls {
		n += r[0]
	}
	return
}
func send(s taker, b *box, a int) { xs := []int{a}; b.Xs = xs; _ = s.Save(xs) }
func B1(s taker, a int) int       { b := &box{}; send(s, b, a); return b.Xs[0] }
func B2(s taker, a int) int       { b := &box{}; send(s, b, a); return sumBox(b) }
func B3(s taker, a int) (n int) {
	b := &box{}
	for i := range 3 {
		send(s, b, a+i)
		n += sumBox(b)
	}
	return
}
func sendCopy(s taker, xs []int) bool { ys := append([]int(nil), xs...); return s.Save(ys) == nil }
func E1(s taker, xs []int) (n int) {
	_ = sendCopy(s, xs)
	for _, x := range xs {
		n += x
	}
	return
}
func E2(s taker, xs []int) (n int) {
	for _, x := range xs {
		if sendCopy(s, xs) {
			n += x
		}
	}
	return
}
func E8(s taker, n int) (k int) {
	r := &parcel{ID: n}
	for i := 0; i < n && i < 4; i++ {
		next := &parcel{ID: r.ID + i}
		_ = s.Ptr(next)
		k += r.ID
		r = next
	}
	return
}
func E9(s taker, n int) (k int) {
	r := &parcel{ID: n}
	for i := 0; i < n && i < 4; i++ {
		next := &parcel{ID: r.ID + i}
		_ = s.Ptr(next)
		k += r.ID
		r = &parcel{ID: k}
	}
	return
}
