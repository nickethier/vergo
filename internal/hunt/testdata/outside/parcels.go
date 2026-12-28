package outside

// Structs from outside whose Meta or Done has no model, see milestone 115.

type parcel struct {
	Key  string
	Meta any
	Val  int
}

type job struct {
	N    int
	Done func(int)
	In   parcel
	Xs   []int
}

type depot interface {
	Item() parcel
	Items() []parcel
	Ptr() *parcel
	Ptrs() []*parcel
	Job() (job, error)
	Jobs() []job
	Keep(it parcel) bool
	Num() int
}

func ParcelVal(d depot) int { return d.Item().Val }
func ParcelSum(d depot) int {
	n := 0
	for i, it := range d.Items() {
		n += it.Val*(i+1) + len(it.Key)
	}
	return n
}
func ParcelPtr(d depot) (string, int) {
	p := d.Ptr()
	if p == nil {
		return "nil", -1
	}
	return p.Key, p.Val
}
func ParcelPtrs(d depot) int {
	n := 0
	for _, p := range d.Ptrs() {
		if p != nil {
			n = n*3 + p.Val
		}
	}
	return n
}
func ParcelJob(d depot) (int, bool) {
	j, err := d.Job()
	return j.N*1000 + j.In.Val*10 + len(j.Xs), err != nil
}
func ParcelJobs(d depot) int {
	n := 0
	for _, j := range d.Jobs() {
		n = n*3 + j.In.Val + j.N
	}
	return n
}

// Stored functions that outside code can call.
func ParcelHook(d depot, a int) int {
	n := a
	it := parcel{Key: "k", Meta: func() { n++ }, Val: a}
	d.Keep(it)
	return n + it.Val
}
func ParcelHooked(d depot, a int) int {
	n := a
	it := parcel{Meta: &n, Val: 2}
	d.Keep(it)
	return n + it.Val
}
func ParcelMine(d depot, a int) int {
	it := d.Item()
	it.Meta = a
	it.Val += a
	return it.Val + d.Num()
}
func ParcelCollect(d depot) int {
	out := append([]parcel(nil), d.Items()...)
	out = append(out, parcel{Val: 4})
	n := 0
	for _, it := range out {
		n = n*2 + it.Val
	}
	return n
}
