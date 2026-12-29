package lent

import (
	"maps"
	"slices"
	"time"
)

type Rec struct {
	N    int
	Name string
	Tags []string
}
type Deep struct {
	R  Rec
	In map[string]int
}
type Lists struct {
	m map[string][]int
	n int
}
type Recs struct {
	m map[string]Rec
	n int
}
type Deeps struct {
	m map[string]Deep
}
type Nest struct {
	m map[string]map[string]int
	n int
}
type Anys struct {
	m    map[string]any
	last any
}
type Sets struct {
	m map[string]struct{}
}
type Times struct {
	m map[int]time.Duration
	t map[string]time.Time
}
type RecLists struct {
	m map[string][]Rec
}

func (l *Lists) Put(k string, xs []int) { l.m[k] = xs; l.n++ }
func (l *Lists) Get(k string) []int     { return l.m[k] }
func (l *Lists) Add(k string, x int)    { l.m[k] = append(l.m[k], x) }

func ListsShare(a, b int) int {
	l := &Lists{m: map[string][]int{}}
	xs := []int{a, b}
	l.Put("x", xs)
	xs[0] = 100
	return l.Get("x")[0]
}
func ListsShareTwo(a, b int) int {
	l := &Lists{m: map[string][]int{}}
	xs := []int{a, b}
	l.Put("x", xs)
	l.Put("y", xs)
	l.m["x"][1] = 7
	return l.Get("y")[1]
}
func ListsWriteBack(a, b int) int {
	l := &Lists{m: map[string][]int{"x": {a, b}}}
	ys := l.Get("x")
	ys[0] = 55
	return l.m["x"][0]
}
func ListsAppendTwice(a, b int) int {
	l := &Lists{m: map[string][]int{"x": make([]int, 0, 8)}}
	p := append(l.m["x"], a)
	q := append(l.m["x"], b)
	return p[0]*1000 + q[0]
}
func ListsAdd(a, b int, k string) int {
	l := &Lists{m: map[string][]int{}}
	l.Add("x", a)
	l.Add(k, b)
	return len(l.m["x"])*10 + len(l.m[k])
}
func ListsAddAlias(a, b int) int {
	l := &Lists{m: map[string][]int{}}
	l.Add("x", a)
	l.Add("x", a)
	l.Add("x", a)
	l.Put("y", l.Get("x"))
	l.Add("x", b)
	l.Add("y", 9)
	return l.m["x"][3]
}
func ListsNil(k string, a int) bool {
	l := &Lists{m: map[string][]int{"x": nil, "y": {}}}
	return l.m[k] == nil
}
func ListsNilMap(k string, a int) int {
	l := &Lists{}
	l.Put(k, []int{a})
	return l.n
}
func ListsGetNil(k string) int {
	var l Lists
	return len(l.Get(k)) + l.n
}
func ListsArg(m map[string][]int, k string, x int) int {
	l := Lists{m: m}
	l.Put(k, []int{x})
	return len(m[k])*100 + len(l.m)
}
func ListsLoop(xs []int, k string) int {
	l := &Lists{m: map[string][]int{}}
	for i, x := range xs {
		if i%2 == 0 {
			l.Put("even", xs[:i])
		} else {
			l.Put(k, []int{x})
		}
	}
	return len(l.m["even"])*100 + len(l.m[k])
}

func (r *Recs) Put(k string, x Rec) { r.m[k] = x; r.n++ }
func (r *Recs) Tag(k, t string) {
	x := r.m[k]
	x.Tags = append(x.Tags, t)
	x.N++
	r.m[k] = x
}
func (r *Recs) Name(k, name string) bool {
	x, ok := r.m[k]
	if !ok {
		return false
	}
	x.Name = name
	r.m[k] = x
	return true
}
func RecsCopy(n int, a, b string) string {
	r := &Recs{m: map[string]Rec{}}
	x := Rec{N: n, Name: a}
	r.Put("k", x)
	x.Name = b
	y := r.m["k"]
	y.N = 4
	return r.m["k"].Name + y.Name + x.Name
}
func RecsTagShare(a, b string) string {
	r := &Recs{m: map[string]Rec{}}
	tags := []string{a, b}
	r.Put("k", Rec{Tags: tags})
	tags[0] = "changed"
	return r.m["k"].Tags[0]
}
func RecsTagTwo(a, b string) string {
	r := &Recs{m: map[string]Rec{}}
	r.Tag("k", "1")
	r.Tag("k", "2")
	r.Tag("k", "3")
	r.Put("j", r.m["k"])
	r.Tag("k", a)
	r.Tag("j", b)
	return r.m["k"].Tags[3]
}
func RecsTagOne(a, b, k string) int {
	r := &Recs{m: map[string]Rec{}}
	r.Tag("k", a)
	r.Tag(k, b)
	return len(r.m["k"].Tags)*10 + r.m[k].N
}
func RecsName(a, k string) int {
	r := &Recs{m: map[string]Rec{"x": {N: 1}}}
	if r.Name(k, a) {
		return len(r.m["x"].Name)
	}
	return -1 - len(r.m)
}
func RecsIndex(k string, i int) string {
	r := &Recs{m: map[string]Rec{"x": {Tags: []string{"p", "q"}}}}
	return r.m[k].Tags[i]
}
func RecsRange(m map[string]Rec) int {
	n := 0
	for _, r := range m {
		n += r.N + len(r.Tags)
	}
	return n
}
func RecsDelete(m map[string]Rec, k string) int {
	r := Recs{m: maps.Clone(m)}
	delete(r.m, k)
	return len(r.m)*100 + len(m)
}

func DeepShare(a int) int {
	d := &Deeps{m: map[string]Deep{"x": {In: map[string]int{"a": 1}}}}
	x := d.m["x"]
	x.In["a"] = a
	return d.m["x"].In["a"]
}
func DeepTwo(a int, k string) int {
	in := map[string]int{"a": a}
	d := &Deeps{m: map[string]Deep{"x": {In: in}}}
	d.m[k] = Deep{In: in, R: Rec{N: 3}}
	in["a"]++
	return d.m["x"].In["a"] + d.m[k].R.N
}
func DeepRead(k, j string, a int) int {
	d := &Deeps{m: map[string]Deep{}}
	d.m[k] = Deep{In: map[string]int{j: a}, R: Rec{N: 3}}
	return d.m["x"].In["a"] + d.m[k].In[j]
}

func (s *Nest) Set(k, j string, v int) {
	in, ok := s.m[k]
	if !ok {
		in = map[string]int{}
		s.m[k] = in
	}
	in[j] = v
	s.n++
}
func NestSet(k, j string, a, b int) int {
	s := &Nest{m: map[string]map[string]int{}}
	s.Set(k, j, a)
	s.Set("x", "y", b)
	return s.m[k][j]*10 + len(s.m)
}
func NestShare(k string, a int) int {
	in := map[string]int{"a": 1}
	s := &Nest{m: map[string]map[string]int{"x": in}}
	s.m[k] = in
	s.m["x"]["a"] = a
	return s.m[k]["a"]
}
func NestNil(k string) bool {
	s := &Nest{m: map[string]map[string]int{"x": nil, "y": {}}}
	return s.m[k] == nil
}
func NestWriteNil(k string) int {
	s := &Nest{m: map[string]map[string]int{"y": {}}}
	s.m[k]["a"] = 1
	return len(s.m)
}
func NestPutArg(m map[string]map[string]int, k string) int {
	s := Nest{m: m}
	s.m[k] = map[string]int{"z": 1}
	return len(m) + len(s.m)*100
}
func NestReplace(k string, a int) int {
	s := &Nest{m: map[string]map[string]int{}}
	in := map[string]int{"a": a}
	s.m[k] = in
	s.m["x"] = map[string]int{"a": 5, "b": 6}
	return len(s.m[k])*10 + s.m["x"]["a"]
}

func (s *Anys) Put(k string, v any) { s.m[k] = v; s.last = v }
func AnysPut(k string, a int, t string) int {
	s := &Anys{m: map[string]any{}}
	s.Put(k, a)
	s.Put("x", t)
	if n, ok := s.m[k].(int); ok {
		return n
	}
	if t, ok := s.last.(string); ok {
		return len(t)
	}
	return -1
}
func AnysPtr(k string, a int) int {
	s := &Anys{m: map[string]any{}}
	r := &Rec{N: a}
	s.Put(k, r)
	r.N++
	if q, ok := s.m["x"].(*Rec); ok {
		return q.N
	}
	return -1
}
func AnysSlice(k string, a int) int {
	s := &Anys{m: map[string]any{}}
	xs := []int{a}
	s.Put(k, xs)
	xs[0]++
	if q, ok := s.m["x"].([]int); ok {
		return q[0]
	}
	return -1
}
func AnysEq(k string, a, b int) bool {
	s := &Anys{m: map[string]any{}}
	s.Put(k, a)
	return s.m[k] == s.last && s.m["x"] == any(b)
}
func AnysEqSlice(k string) bool {
	s := &Anys{m: map[string]any{}}
	s.Put(k, []int{1})
	return s.m["x"] == s.last
}
func AnysNil(k string) bool {
	s := &Anys{m: map[string]any{"x": nil}}
	_, ok := s.m[k]
	return ok && s.m[k] == nil
}
func AnysAssert(k string, a int) int {
	s := &Anys{m: map[string]any{"x": a}}
	return s.m[k].(int)
}
func AnysSwitch(k string, a int) int {
	s := &Anys{m: map[string]any{"x": a, "y": "text", "z": Rec{N: a}}}
	switch v := s.m[k].(type) {
	case int:
		return v
	case string:
		return len(v)
	case Rec:
		return v.N * 2
	case nil:
		return -7
	}
	return -1
}
func AnysNested(k string, a int) int {
	s := &Anys{m: map[string]any{"in": map[string]any{"a": a}}}
	in, ok := s.m[k].(map[string]any)
	if !ok {
		return -1
	}
	n, _ := in["a"].(int)
	return n
}

func (s *Sets) Add(k string) bool {
	if _, ok := s.m[k]; ok {
		return false
	}
	s.m[k] = struct{}{}
	return true
}
func SetsAdd(ks []string) int {
	s := &Sets{m: map[string]struct{}{}}
	n := 0
	for _, k := range ks {
		if s.Add(k) {
			n++
		}
	}
	return n*100 + len(s.m)
}
func SetsNew(ks []string) int {
	seen := make(map[string]struct{}, len(ks))
	for _, k := range ks {
		seen[k] = struct{}{}
	}
	return len(seen)
}

func (t *Times) Put(k int, d time.Duration) { t.m[k] += d }
func TimesPut(k int, a, b int) int {
	t := &Times{m: map[int]time.Duration{}}
	t.Put(k, time.Duration(a))
	t.Put(3, time.Duration(b))
	return int(t.m[k])
}
func TimesZero(k string) bool {
	t := &Times{t: map[string]time.Time{"x": time.Unix(5, 0)}}
	delete(t.t, "y")
	return t.t[k].IsZero()
}

func RecListsShare(a, b int) int {
	s := &RecLists{m: map[string][]Rec{}}
	rs := []Rec{{N: a}, {N: b}}
	s.m["x"] = rs
	rs[1].N = 77
	return s.m["x"][1].N
}
func RecListsWrite(a, b int) int {
	s := &RecLists{m: map[string][]Rec{"x": {{N: a}, {N: b}}}}
	s.m["x"][0].N = 5
	return s.m["x"][0].N + s.m["x"][1].N
}
func RecListsRead(k string, a, i int) int {
	s := &RecLists{m: map[string][]Rec{"x": {{N: a}, {N: 2}}}}
	return s.m[k][i].N
}

func FilterRecs(m map[string]Rec, n int) int {
	out := map[string]Rec{}
	for k, r := range m {
		if r.N > n {
			out[k] = r
		}
	}
	return len(out)
}
func InvertLists(m map[string][]int) int {
	out := map[int][]string{}
	for _, k := range slices.Sorted(maps.Keys(m)) {
		for _, x := range m[k] {
			out[x] = append(out[x], k)
		}
	}
	return len(out)
}
func SumNested(m map[string]map[string]int) int {
	n := 0
	for _, in := range m {
		for _, v := range in {
			n += v
		}
	}
	return n
}
func OrderRead(a int) int {
	l := &Lists{m: map[string][]int{"x": {a}}}
	f := func() int { l.Put("x", nil); return 1 }
	return len(l.m["x"]) + f()*10
}
func Snapshot(a int, k string) int {
	l := Lists{m: map[string][]int{"x": {a}}}
	c := l
	c.Put(k, []int{1, 2})
	return len(l.m[k])*10 + l.n
}
