package quota

type Quota struct{ Remaining uint64 }

func (q Quota) Take(n uint64) (Quota, bool) {
	if n > q.Remaining {
		return q, false
	}
	q.Remaining -= n
	return q, true
}

func (q Quota) Reset() Quota { return Quota{} }
