package chain

// Query is built by chained calls. Each method returns its own receiver.
type Query struct {
	limit int64
	skip  int64
	name  string
	bad   bool
	tags  map[string]string
}

func New() *Query { return &Query{limit: 10, tags: map[string]string{}} }

// Limit returns the receiver on both paths.
func (q *Query) Limit(n int64) *Query {
	if n < 0 {
		q.bad = true
		return q
	}
	q.limit = n
	return q
}

func (q *Query) Skip(n int64) *Query  { q.skip = n; return q }
func (q *Query) Name(s string) *Query { q.name = s; return q }

// Page returns what the last call in a chain returns.
func (q *Query) Page(page, size int64) *Query { return q.Limit(size).Skip(page * size) }

// Both gives the receiver a second name and writes through it.
func (q *Query) Both(n int64) *Query {
	r := q.Limit(n).Skip(n)
	r.bad = false
	return q
}

func (q *Query) Clear() { q.Limit(0).Skip(0).Name("") }

func (q *Query) End() int64 { return q.skip + q.limit }

// Build returns the new struct at the start of the chain.
func Build(n int64) *Query { return New().Limit(n).Name("all") }

// Total reads the struct at the end of a chain.
func Total(page, size int64) int64 { return New().Page(page, size).End() }

// Alias is a rule: both names stand for one struct.
func Alias(n int64) bool {
	q := New()
	r := q.Skip(n)
	r.limit = 5
	return q.limit == 5 && q.skip == n && r.skip == n
}

// Field reads a field of the pointer that a call returned.
func Field(n int64) int64 { return New().Limit(n).limit }

// Chosen branches between calls on one struct.
func Chosen(n int64, all bool) int64 {
	q := New()
	if all {
		q.Limit(n)
	} else {
		q.Skip(n).Limit(1)
	}
	return q.End()
}

// The remaining functions stay outside the model.

var last *Query

func (q *Query) Same() *Query { return q }
func (q *Query) Maybe(n int64) *Query {
	q.skip = n
	if n < 0 {
		return nil
	}
	return q
}
func (q *Query) Pair(n int64) (*Query, int64) { q.skip = n; return q, n }
func (q *Query) Saved(n int64) *Query         { q.skip = n; last = q; return q }
func (q *Query) Clone() *Query                { c := *q; return &c }
func (q *Query) Last() *Query                 { q.skip = 1; return last }
func (q *Query) Again(n int64) *Query         { q.skip = n; return q.Again(n) }
func (q *Query) Next() *Query                 { q.skip = 1; return New() }
func Before(n int64) int64                    { q := New(); return q.limit + q.Limit(n).limit }
func Inside(n int64) int64                    { q := New(); return q.Limit(n).Skip(q.limit).End() }
func Twice(n int64) (*Query, *Query)          { q := New(); return q, q.Limit(n) }
func Kept(n int64)                            { last = New().Limit(n) }
func Reads(n int64) int                       { return len(New().Limit(n).tags) }
