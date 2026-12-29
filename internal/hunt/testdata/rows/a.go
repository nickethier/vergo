// Package rows appends to lists inside of the elements of lists, also when two
// elements or variables have the same list.
package rows

import ()

type Row struct {
	K    string
	Vals []int
}
type Tab struct {
	Rows []Row
	N    int
}

func sum(xs []int) int {
	n := 0
	for i, x := range xs {
		n = n*7 + x + i
	}
	return n
}
func total(rs []Row) int {
	n := 0
	for _, r := range rs {
		n = n*31 + len(r.Vals)
	}
	return n
}

func base() []Row { return []Row{{Vals: []int{1, 2, 3}}, {K: "b"}} }

// Twice from the old element.
func ForkElem(a, b int) int {
	r := base()
	r[0].Vals = append(r[0].Vals, 9)
	x := append(r[0].Vals, a)
	y := append(r[0].Vals, b)
	return x[4]*3 + y[4]
}
func ForkStored(a, b int) int {
	r := base()
	r[0].Vals = append(r[0].Vals, 9)
	x := append(r[0].Vals, a)
	r[0].Vals = append(r[0].Vals, b)
	return x[4]*3 + r[0].Vals[4]
}
func ForkVar(a, b int) int {
	r := base()
	r[0].Vals = append(r[0].Vals, 9)
	v := r[0].Vals
	v = append(v, a)
	w := append(v, b)
	r[0].Vals = append(r[0].Vals, b)
	return w[4]
}
func ForkFresh(a, b int) int {
	r := base()
	x := append(r[0].Vals, 1)
	y := append(x, a)
	z := append(x, b)
	return y[4]*3 + z[4]
}
func ChainOK(a, b int) int {
	r := base()
	r[0].Vals = append(r[0].Vals, a)
	r[0].Vals = append(r[0].Vals, b)
	r[1].Vals = append(r[1].Vals, b)
	r[0].Vals = append(r[0].Vals, a)
	return r[0].Vals[3] + 5*r[0].Vals[4] + 7*r[1].Vals[0] + sum(r[0].Vals)
}

// Two elements with one slice.
func SwapRows(a, b, i, j int) int {
	r := base()
	r[0].Vals = append(r[0].Vals, 9)
	r[1] = r[0]
	r[0].Vals = append(r[0].Vals, a)
	r[1].Vals = append(r[1].Vals, b)
	return r[0].Vals[4]
}
func Restore(a, b int) int {
	r := base()
	r[0].Vals = append(r[0].Vals, 9)
	old := r[0]
	r[0].Vals = append(r[0].Vals, a)
	x := r[0].Vals
	r[0] = old
	r[0].Vals = append(r[0].Vals, b)
	return x[4]
}
func AliasIndex(a, b, i, j int) int {
	r := base()
	i, j = i&1, j&1
	r[i].Vals = append(r[i].Vals, 9)
	x := r[i].Vals
	r[j].Vals = append(r[j].Vals, a)
	r[i].Vals = append(r[i].Vals, b)
	return len(x) + sum(r[0].Vals) + sum(r[1].Vals)*3
}
func AliasOld(a, b, i, j int) int {
	r := base()
	i, j = i&1, j&1
	r[i].Vals = append(r[i].Vals, 9)
	p := r[j]
	r[i].Vals = append(r[i].Vals, a)
	x := r[i].Vals
	r[j] = p
	r[j].Vals = append(r[j].Vals, b)
	return sum(x)
}

// Two lists with the same elements.
func CopyList(a, b int) int {
	r := base()
	r[0].Vals = append(r[0].Vals, 9)
	s := append([]Row(nil), r...)
	r[0].Vals = append(r[0].Vals, a)
	s[0].Vals = append(s[0].Vals, b)
	return r[0].Vals[4]
}
func CopyListOK(a, b int) int {
	r := base()
	r[0].Vals = append(r[0].Vals, 9)
	s := append([]Row(nil), r...)
	s[0].Vals = append(s[0].Vals, b)
	return len(r[0].Vals) + s[0].Vals[4]
}
func Doubled(a, b int) int {
	r := base()
	r[0].Vals = append(r[0].Vals, 9)
	r = append(r, r...)
	r[0].Vals = append(r[0].Vals, a)
	r[2].Vals = append(r[2].Vals, b)
	return r[0].Vals[4]
}
func Shared(a, b int) int {
	v := make([]int, 0, 4)
	r := []Row{{Vals: v}, {Vals: v}}
	r[0].Vals = append(r[0].Vals, a)
	r[1].Vals = append(r[1].Vals, b)
	return r[0].Vals[0]
}
func SharedOut(a, b int) int {
	v := make([]int, 0, 4)
	r := []Row{{Vals: v}}
	r[0].Vals = append(r[0].Vals, a)
	v = append(v, b)
	return r[0].Vals[0]
}
func SharedNil(a, b int) int {
	var v []int
	r := []Row{{Vals: v}, {Vals: v}}
	r[0].Vals = append(r[0].Vals, a)
	r[1].Vals = append(r[1].Vals, b)
	v = append(v, 4)
	return r[0].Vals[0] + v[0]
}

// Loops.
func Group(xs []int) int {
	r := make([]Row, 3)
	for _, x := range xs {
		i := x & 1
		r[i].Vals = append(r[i].Vals, x)
	}
	return sum(r[0].Vals)*3 + sum(r[1].Vals) + total(r)
}
func GroupFind(ks []string) int {
	var rs []Row
	for n, k := range ks {
		found := false
		for i := range rs {
			if rs[i].K == k {
				rs[i].Vals = append(rs[i].Vals, n)
				found = true
				break
			}
		}
		if !found {
			rs = append(rs, Row{K: k, Vals: []int{n}})
		}
	}
	return total(rs)
}
func LoopLast(xs []int) int {
	var rs []Row
	for _, x := range xs {
		if x < 0 || len(rs) == 0 {
			rs = append(rs, Row{})
		}
		last := &rs[len(rs)-1]
		last.Vals = append(last.Vals, x)
	}
	n := 0
	for _, r := range rs {
		n = n*3 + sum(r.Vals)
	}
	return n
}
func LoopKeep(xs []int) int {
	r := base()
	var old []int
	n := 0
	for _, x := range xs {
		old = append(r[0].Vals, x)
		if x > 0 {
			r[0].Vals = append(r[0].Vals, 5)
		}
		n += old[len(old)-1]
	}
	return n
}
func LoopTwoLists(xs []int) int {
	r := base()
	s := r
	for i, x := range xs {
		if i&1 == 0 {
			r = append(r, Row{})
			r[0].Vals = append(r[0].Vals, x)
		} else {
			s = append(s, Row{})
			s[0].Vals = append(s[0].Vals, x)
		}
	}
	return sum(r[0].Vals) + 3*sum(s[0].Vals)
}
func LoopArg(rs []Row, xs []int) int {
	var last []int
	n := 0
	for _, x := range xs {
		if len(rs) == 0 {
			return n
		}
		v := append(rs[0].Vals, x)
		if len(last) > 0 {
			n += last[len(last)-1]
		}
		last = v
	}
	return n
}
func LoopRowVar(xs []int) int {
	var rs []Row
	cur := Row{}
	for _, x := range xs {
		if x < 0 {
			rs = append(rs, cur)
			cur = Row{}
			continue
		}
		cur.Vals = append(cur.Vals, x)
	}
	rs = append(rs, cur)
	rs[0].Vals = append(rs[0].Vals, 3)
	cur.Vals = append(cur.Vals, 4)
	return sum(rs[0].Vals)
}

// Calls.
func add(rs []Row, i, v int) {
	if i >= 0 && i < len(rs) {
		_ = append(rs[i].Vals, v)
	}
}
func addv(xs []int, v int) []int { return append(xs, v) }
func pick(rs []Row, i int) []int { return rs[i].Vals }
func (t *Tab) Add(k string, v int) {
	for i := range t.Rows {
		if t.Rows[i].K == k {
			t.Rows[i].Vals = append(t.Rows[i].Vals, v)
			return
		}
	}
	t.Rows = append(t.Rows, Row{K: k, Vals: []int{v}})
	t.N++
}
func (t *Tab) Peek(k string, v int) []int {
	for i := range t.Rows {
		if t.Rows[i].K == k {
			return append(t.Rows[i].Vals, v)
		}
	}
	return nil
}
func CallAdd(a, b int) int {
	r := base()
	r[0].Vals = append(r[0].Vals, 8)
	r[0].Vals = append(r[0].Vals, a)
	x := r[0].Vals[:4]
	add(r, 0, b)
	return sum(r[0].Vals) + len(x)
}
func CallAddv(a, b int) int {
	r := base()
	r[0].Vals = addv(r[0].Vals, a)
	r[0].Vals = addv(r[0].Vals, b)
	return sum(r[0].Vals)
}
func CallAddvFork(a, b int) int {
	r := base()
	r[0].Vals = addv(r[0].Vals, 1)
	x := addv(r[0].Vals, a)
	y := addv(r[0].Vals, b)
	return x[4]*3 + y[4]
}
func CallPick(a, b int) int {
	r := base()
	r[0].Vals = append(r[0].Vals, 1)
	x := append(pick(r, 0), a)
	r[0].Vals = append(r[0].Vals, b)
	return x[4]
}
func TabAdd(k string, a, b, c int) int {
	var t Tab
	t.Add(k, a)
	t.Add("x", b)
	t.Add(k, c)
	t.Add(k, a)
	return total(t.Rows) + sum(t.Rows[0].Vals)*3
}
func TabPeek(k string, a, b, c int) int {
	var t Tab
	t.Add(k, a)
	t.Add(k, b)
	t.Add(k, c)
	x := t.Peek(k, 1)
	y := t.Peek(k, 2)
	return x[3]*3 + y[3]
}
func TabPeekAdd(k string, a, b, c int) int {
	var t Tab
	t.Add(k, a)
	t.Add(k, b)
	t.Add(k, c)
	x := t.Peek(k, 1)
	t.Add(k, 2)
	return x[3]*3 + t.Rows[0].Vals[3]
}
func TabCopy(k string, a, b, c int) int {
	var t Tab
	t.Add(k, a)
	t.Add(k, b)
	t.Add(k, c)
	u := t
	t.Add(k, 1)
	u.Add(k, 2)
	return t.Rows[0].Vals[3]*3 + u.Rows[0].Vals[3]
}
func TabLoop(ks []string) int {
	var t Tab
	for i, k := range ks {
		t.Add(k, i)
	}
	n := 0
	for _, r := range t.Rows {
		n = n*13 + sum(r.Vals)
	}
	return n + t.N
}
func TabLoopCopy(ks []string) int {
	var t, u Tab
	n := 0
	for i, k := range ks {
		t.Add(k, i)
		if i == 2 {
			u = t
		}
		if i > 2 {
			u.Add(k, 100+i)
		}
	}
	for _, r := range t.Rows {
		n = n*13 + sum(r.Vals)
	}
	return n + t.N
}
func Remove(a, b int) int {
	r := []Row{{Vals: []int{1}}, {Vals: []int{2}}, {Vals: []int{3}}}
	r[1].Vals = append(r[1].Vals, a)
	r = append(r[:0], r[1:]...)
	r[0].Vals = append(r[0].Vals, b)
	r[1].Vals = append(r[1].Vals, a)
	return sum(r[0].Vals)*3 + sum(r[1].Vals)
}
func RemoveNone(a, b int) int {
	r := []Row{{Vals: []int{1}}, {Vals: []int{2}}, {Vals: []int{3}}}
	r[1].Vals = append(r[1].Vals, 7, 7)
	r = append(r[:2], r[1:]...)
	r[1].Vals = append(r[1].Vals, b)
	r[2].Vals = append(r[2].Vals, a)
	return r[1].Vals[3]
}
func InMap(a, b int) int {
	r := base()
	r[0].Vals = append(r[0].Vals, 9)
	m := map[string]Row{"a": r[0]}
	x := append(m["a"].Vals, a)
	r[0].Vals = append(r[0].Vals, b)
	return x[4]
}
func InMapRead(a, b int) int {
	r := base()
	r[0].Vals = append(r[0].Vals, 9)
	m := map[string]Row{"a": r[0]}
	r[0].Vals = append(r[0].Vals, b)
	return len(m["a"].Vals) + m["a"].Vals[3]
}
func ArgAppend(rs []Row, v int) []int {
	if len(rs) == 0 {
		return nil
	}
	return append(rs[0].Vals, v)
}
func Reset(a, b int) int {
	r := base()
	x := r[0].Vals
	r[0].Vals = append(r[0].Vals[:0], a, b)
	return x[0]
}
func StoreInner(a, b int) int {
	r := base()
	x := r[0].Vals
	r[0].Vals = append(r[0].Vals, a)
	x[0] = b
	return r[0].Vals[0]
}
func StoreInner2(a, b int) int {
	x := []int{1, 2, 3}
	r := []Row{{Vals: x}}
	x[0] = b
	return r[0].Vals[0]
}
func StoreInner3(a, b int) int {
	x := []int{1, 2, 3}
	x[0] = b
	r := []Row{{Vals: x}}
	r[0].Vals = append(r[0].Vals, a)
	return r[0].Vals[0] + x[0]
}

type Two struct{ A, B []int }

func TwoFields(xs []int) int {
	var rs []Two
	for _, x := range xs {
		if x < 0 || len(rs) == 0 {
			rs = append(rs, Two{A: []int{1}})
		}
		last := &rs[len(rs)-1]
		last.A = append(last.A, x)
		last.B = append(last.B, x+1)
		last.A = append(last.A, x+2)
	}
	n := 0
	for _, r := range rs {
		n = n*3 + sum(r.A)*5 + sum(r.B)
	}
	return n
}
func CrossFields(a, b int) int {
	rs := []Two{{A: []int{1}}}
	rs[0].A = append(rs[0].A, a)
	rs[0].A = append(rs[0].A, a)
	rs[0].B = rs[0].A
	rs[0].A = append(rs[0].A, a)
	rs[0].B = append(rs[0].B, b)
	return sum(rs[0].A)
}
func CrossAppend(a, b int) int {
	rs := []Two{{A: []int{1}}}
	rs[0].A = append(rs[0].A, a)
	rs[0].A = append(rs[0].A, a)
	rs[0].B = append(rs[0].A, b)
	rs[0].A = append(rs[0].A, a)
	return sum(rs[0].B)
}
func SwapFields(a, b int) int {
	rs := []Two{{A: []int{1, 2, 3}, B: []int{4}}}
	rs[0].A = append(rs[0].A, a)
	rs[0].A, rs[0].B = rs[0].B, rs[0].A
	x := append(rs[0].B, 5)
	rs[0].B = append(rs[0].B, b)
	return sum(x)
}

type S struct {
	ID     string
	Hits   int
	Scopes []string
}
type Store struct {
	Ss []S
	N  int
}

func (s *Store) Grant(id, scope string) bool {
	for i := range s.Ss {
		x := &s.Ss[i]
		if x.ID != id {
			continue
		}
		for _, have := range x.Scopes {
			if have == scope {
				x.Hits++
				return false
			}
		}
		x.Scopes = append(x.Scopes, scope)
		return true
	}
	return false
}
func E1(a, b, c string) int {
	s := Store{Ss: []S{{ID: a}, {ID: b}}}
	s.Grant(b, c)
	s.Grant(b, a)
	s.Grant(b, c)
	s.Grant(a, c)
	n := 0
	for _, x := range s.Ss {
		n = n*7 + len(x.Scopes) + 3*x.Hits
	}
	return n
}

// The slice is replaced while the pointer lives.
func (s *Store) Move(id string, k int) int {
	n := 0
	for i := range s.Ss {
		x := &s.Ss[i]
		s.Ss = append([]S(nil), s.Ss...)
		for j := 0; j < k&3; j++ {
			x.Hits++
			n += x.Hits
		}
		n += s.Ss[i].Hits * 100
	}
	return n
}
func E2(a, b, c string, k int) int {
	s := Store{Ss: []S{{ID: a}, {ID: b}}}
	return s.Move(a, k)
}
func (s *Store) Bump(k int) int {
	n := 0
	for i := range s.Ss {
		x := &s.Ss[i]
		for j := 0; j < k&3; j++ {
			x.Hits++
			s.Ss[0].Hits += 2
			n = n*3 + x.Hits
		}
	}
	return n
}
func E3(a, b, c string, k int) int {
	s := Store{Ss: []S{{ID: a}, {ID: b}}}
	return s.Bump(k)*10 + s.Ss[1].Hits
}
func (s *Store) Index(k int) int { // the index changes while the pointer lives
	n, i := 0, 0
	for i < len(s.Ss) {
		x := &s.Ss[i]
		for j := 0; j < 3; j++ {
			i++
			x.Hits += i
		}
		n = n*5 + x.Hits
	}
	return n
}
func E4(a, b, c string, k int) int {
	s := Store{Ss: []S{{ID: a}, {ID: b}, {ID: c}, {}, {}}}
	n := s.Index(k)
	for _, x := range s.Ss {
		n = n*3 + x.Hits
	}
	return n
}
func (s *Store) Other(t string) int {
	for i := range s.Ss {
		x := &s.Ss[i]
		for _, c := range t {
			if c == 'a' {
				s.Ss = append(s.Ss, S{ID: "z"})
			}
			x.Hits++
		}
		if i > 3 {
			break
		}
	}
	return s.Ss[0].Hits
}
func E5(a, b, c string, k int) int {
	s := Store{Ss: []S{{ID: a}, {ID: b}, {ID: c}, {}, {}}}
	return s.Other(a)
}
func E6(ks []string) int {
	var ss []S
	for _, k := range ks {
		if len(ss) == 0 || k == "" {
			ss = append(ss, S{ID: k})
		}
		x := &ss[len(ss)-1]
		found := false
		for _, h := range x.Scopes {
			if h == k {
				found = true
			}
		}
		if !found {
			x.Scopes = append(x.Scopes, k)
		}
		x.Hits++
	}
	n := 0
	for _, x := range ss {
		n = n*7 + len(x.Scopes) + 3*x.Hits
	}
	return n
}
