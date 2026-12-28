package rings

func RuleSplitCount(total, n int) bool { return n < 1 || len(Split(total, n)) == n }
func RuleSplitFair(total, n, i, j int) bool {
	if total < 0 || n < 1 || i < 0 || j < i || j >= n {
		return true
	}
	s := Split(total, n)
	return s[i] >= s[j] && s[i]-s[j] <= 1
}
func RulePushPop(v int) bool {
	r := NewRing(3)
	r.Push(v)
	got, ok := r.Pop()
	return ok && got == v
}
func RuleRingOrder(a, b int) bool {
	r := NewRing(2)
	r.Push(a)
	r.Push(b)
	x, _ := r.Pop()
	y, _ := r.Pop()
	return x == a && y == b
}
func RulePortInRange(s string) bool {
	_, p, err := ParseHostPort(s)
	return err != nil || p >= 1 && p <= 65535
}
func RulePageSize(us []User, p, n int) bool { return n < 1 || len(PageUsers(us, p, n)) <= n }
func RuleTotalEmpty(o Order) bool           { return len(o.Lines) != 0 || o.Total() == 0 }
