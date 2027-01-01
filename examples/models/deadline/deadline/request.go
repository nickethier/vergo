package deadline

type Request struct {
	Pending bool
	Polls   int
}

func (r *Request) Submit() { *r = Request{Pending: true} }

// Poll can defer a busy request once. The second poll must complete it.
func (r *Request) Poll(busy bool) {
	r.Polls++
	if !busy || r.Polls > 2 { // Seeded bug. Review the failing trace before fixing.
		r.Pending = false
	}
}
