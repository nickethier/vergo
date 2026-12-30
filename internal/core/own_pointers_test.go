package core

import (
	"strings"
	"testing"
)

// The copy of a rule works on copies of the structs behind its pointers. That is
// wrong if something else leads to such a struct, or if the rule can hold for nil
// without its own test. The package inputs of internal/hunt/testdata compares the
// accepted ones with compiled Go.
func TestOwnInputs(t *testing.T) {
	const code = `package shop

type Queue struct {
	runs  []int
	next  *Queue
	last  int
}

type Job struct {
	id   [4]byte
	runs []int
	n    int
}

type Holder interface{ Clear() }

func (j *Job) Clear() { j.runs = nil }
func (j *Job) Keep(n int) {
	var kept []int
	for _, r := range j.runs {
		if r > n {
			kept = append(kept, r)
		}
	}
	j.runs = kept
}
func (q *Queue) Clear() { q.runs = nil }
func (j *Job) Safe() {
	if j != nil {
		j.runs = nil
	}
}

type Box struct{ runs []int }

func (b *Box) Clear() { b.runs = nil }
func IsBox(v any) bool { _, ok := v.(*Box); return ok }
`
	rules := map[string]struct {
		body  string
		ready bool
	}{
		"Clear":     {"(j *Job) bool { if j == nil { return true }; j.Clear(); return len(j.runs) == 0 }", true},
		"Keep":      {"(j *Job, n int) bool { if j == nil || n < 0 { return true }; j.Keep(n); return len(j.runs) == 0 || j.runs[0] > n }", true},
		"Field":     {"(j *Job, n int) bool { j.n = n; j.Clear(); return len(j.runs) == 0 }", true},
		"Any":       {"(j *Job, v any) bool { if j == nil { return true }; j.Clear(); return v != nil || len(j.runs) == 0 }", true},
		"Asserted":  {"(b *Box, v any) bool { if b == nil { return true }; b.Clear(); x, ok := v.(*Box); return !ok || x == nil || len(x.runs) == 0 }", false},
		"New":       {"(n int) bool { j := &Job{n: n}; j.Keep(n); k := j; k.Keep(1); return len(j.runs) == 0 }", true},
		"Local":     {"(runs []int, n int) bool { j := &Job{runs: runs}; j.Keep(n); return len(j.runs) == 0 || j.runs[0] > n }", true},
		"Two":       {"(j, k *Job) bool { if j == nil || k == nil { return true }; j.Clear(); return len(k.runs) == 0 }", false},
		"List":      {"(j *Job, all []Job) bool { if j == nil || len(all) == 0 { return true }; j.Clear(); return len(all[0].runs) == 0 }", false},
		"Pointers":  {"(j *Job, all []*Job) bool { if j == nil || len(all) == 0 || all[0] == nil { return true }; j.Clear(); return len(all[0].runs) == 0 }", false},
		"Part":      {"(j *Job, n *int) bool { if j == nil || n == nil { return true }; j.n = 3; j.Clear(); return *n == 3 }", false},
		"Bytes":     {"(j *Job, b []byte) bool { if j == nil || len(b) == 0 { return true }; j.id[0] = 3; j.Clear(); return b[0] == 3 }", false},
		"Linked":    {"(q *Queue) bool { if q == nil || q.next == nil { return true }; q.Clear(); return len(q.next.runs) == 0 }", false},
		"Interface": {"(j *Job, h Holder) bool { if j == nil || h == nil { return true }; j.Keep(1); h.Clear(); return len(j.runs) == 0 }", false},
		"CalleeNil": {"(j *Job) bool { j.Safe(); return j == nil }", false},
		"Later":     {"(j *Job, n int) bool { if n > 3 { j.Keep(n) }; return j == nil || n > 3 }", false},
		"Changed":   {"(j *Job, n int) bool { if j == nil { return true }; if n > 3 { j = &Job{} }; j.Keep(n); return len(j.runs) == 0 }", false},
	}
	var b strings.Builder
	b.WriteString("package shop\n\n")
	for name, r := range rules {
		b.WriteString("func Rule" + name + r.body + "\n")
	}
	report, err := Rules(suggestModule(t, map[string]string{"code.go": code, "code_test.go": b.String()}), nil)
	if err != nil {
		t.Fatal(err, report.Errors)
	}
	if len(report.Rules) != len(rules) {
		t.Errorf("%d rules, want %d", len(report.Rules), len(rules))
	}
	for _, r := range report.Rules {
		if ready := r.Status == RuleReady; ready != rules[strings.TrimPrefix(r.Name, "Rule")].ready {
			t.Errorf("%s: ready %v, issue %+v", r.Name, ready, r.Issue)
		}
	}
}

// Options write to a struct that the function calling them has made. The
// package options of internal/hunt/testdata compares such code with compiled Go.
func TestOptionPointers(t *testing.T) {
	const code = `package shop

type order struct{ target, dir int }

type op struct {
	key    []byte
	sort   *order
	prefix bool
	n      int
}

type option func(*op)

func newOp() *op { return &op{key: []byte("")} }

var kept = &op{}

func keptOp() *op { return kept }
func eitherOp(b bool) *op {
	if b {
		return kept
	}
	return &op{}
}

func copyOp(o *op) *op {
	if o == nil {
		return nil
	}
	return &op{n: o.n}
}

func (o *op) apply(opts []option) {
	for _, f := range opts {
		f(o)
	}
}

func withSort(t, d int) option {
	return func(o *op) {
		if t == 0 && d == 1 {
			d = 0
		}
		o.sort = &order{t, d}
	}
}
func withPrefix(o *op)       { o.prefix = true }
func withCount(n int) option { return func(o *op) { o.n += n } }

func isPrefix(opts []option) bool {
	o := newOp()
	o.apply(opts)
	return o.prefix
}

func get(key string, opts ...option) op {
	if isPrefix(opts) && isPrefix(opts) {
		panic("twice")
	}
	o := op{key: []byte(key)}
	o.apply(opts)
	return o
}
`
	// unfold.go models some of these that own_pointers.go refuses.
	rules := map[string]struct {
		body  string
		ready bool
	}{
		"Sort":     {"(t, d int) bool { o := get(\"a\", withSort(t, d)); return o.sort.target == t }", true},
		"Two":      {"(n int) bool { o := get(\"a\", withPrefix, withCount(n)); return o.prefix && o.n == n && o.sort == nil }", true},
		"Made":     {"(n int) bool { o := newOp(); withCount(n)(o); return o.n == n }", true},
		"Apart":    {"(n int) bool { o, p := newOp(), newOp(); withCount(n)(o); return o.n == n && p.n == 0 }", true},
		"Copied":   {"(n int) bool { o := copyOp(&op{n: n}); o.n++; o.sort = &order{}; return o.n == n+1 }", true},
		"Nil":      {"(n int) bool { o := copyOp(nil); if o == nil { return true }; o.n++; return o.n == n }", true},
		"Later":    {"(n int) bool { o := copyOp(nil); if n > 3 { return true }; o.n++; o.sort = &order{}; return o.n == n }", true},
		"Recovers": {"(n int) (ok bool) { defer func() { ok = recover() != nil }(); o := copyOp(nil); o.n = 3; o.sort = &order{}; return o.n == n }", false},
		"Kept":     {"(n int) bool { o := keptOp(); withCount(n)(o); return keptOp().n == n }", false},
		"Either":   {"(b bool, n int) bool { o := eitherOp(b); withCount(n)(o); return o.n == n }", false},
		"Compared": {"(n int) bool { o, p := newOp(), newOp(); withCount(n)(o); return o != p }", true},
		"Listed":   {"(n int) bool { o := newOp(); l := []*op{o}; withCount(n)(o); return l[0].n == n }", true},
		"Shared":   {"(t, d int) bool { o := get(\"a\", withSort(t, d)); p := o; p.sort.dir = 7; return o.sort.dir == 7 }", true},
	}
	var b strings.Builder
	b.WriteString("package shop\n\n")
	for name, r := range rules {
		b.WriteString("func Rule" + name + r.body + "\n")
	}
	report, err := Rules(suggestModule(t, map[string]string{"code.go": code, "code_test.go": b.String()}), nil)
	if err != nil {
		t.Fatal(err, report.Errors)
	}
	if len(report.Rules) != len(rules) {
		t.Errorf("%d rules, want %d", len(report.Rules), len(rules))
	}
	for _, r := range report.Rules {
		if ready := r.Status == RuleReady; ready != rules[strings.TrimPrefix(r.Name, "Rule")].ready {
			t.Errorf("%s: ready %v, issue %+v", r.Name, ready, r.Issue)
		}
	}
}
