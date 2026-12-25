package main

import (
	"os"
	"os/exec"
	"strings"
	"testing"
)

const loopSource = `package pay

func Min(xs []int, start int) int {
	m := start
	for _, x := range xs {
		if x < m {
			m = x
		}
	}
	return m
}

func Even(x uint32) bool { return x%2 == 0 }

func Index(xs []int, x int) int {
	for i := range xs {
		if xs[i] == x {
			return i
		}
	}
	return -1
}

func Sum(xs []uint64) (n uint64) {
	for _, x := range xs {
		n += x
	}
	return n
}
`

// Each rule needs another kind of fact about its loop. Each false rule fails
// in another way: the result, a panic, wrapping around, or never ending.
const loopTests = `package pay

func RuleBackoff(attempt int) bool {
	d := 100
	for i := 0; i < attempt; i++ {
		d *= 2
		if d > 30000 {
			return true
		}
	}
	return d >= 100 && d <= 30000
}

func RuleMax(xs []int, i int) bool {
	m := 0
	for _, x := range xs {
		if x > m {
			m = x
		}
	}
	return i < 0 || i >= len(xs) || xs[i] <= m
}

func RuleContains(xs []int, i int) bool {
	if i < 0 || i >= len(xs) {
		return true
	}
	for _, x := range xs {
		if x == xs[i] {
			return true
		}
	}
	return false
}

func RuleSorted(xs []int, j int) bool {
	for i := 1; i < len(xs); i++ {
		if xs[i] < xs[i-1] {
			return true
		}
	}
	return j < 1 || j >= len(xs) || xs[j-1] <= xs[j]
}

func RuleSpaces(s string) bool {
	n := 0
	for i := 0; i < len(s); i++ {
		if s[i] == ' ' {
			n++
		}
	}
	return n >= 0 && n <= len(s)
}

func RuleGCD(a, b uint64) bool {
	if a == 0 || b == 0 {
		return true
	}
	x, y := a, b
	for y != 0 {
		x, y = y, x%y
	}
	return x <= b
}

func RuleSearch(xs []int, want int) bool {
	lo, hi := 0, len(xs)
	for lo < hi {
		mid := int(uint(lo+hi) >> 1)
		if xs[mid] < want {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	return lo >= 0 && lo <= len(xs)
}

func RuleLastSeven(xs []int) bool {
	seen, at := false, -1
	for i, x := range xs {
		if x == 7 {
			seen, at = true, i
		}
	}
	return !seen || at >= 0 && at < len(xs)
}

func RuleMin(xs []int, start int) bool { return Min(xs, start) <= start }

func RuleDoubles(n uint8) bool {
	for i := uint32(0); i < uint32(n); i++ {
		if !Even(2 * i) {
			return false
		}
	}
	return true
}

func RuleIndexFinds(xs []int, x int) bool {
	i := Index(xs, x)
	return i < 0 || xs[i] == x
}

func RuleIndexFirst(xs []int, i int) bool {
	if i < 0 || i >= len(xs) {
		return true
	}
	j := Index(xs, xs[i])
	return j >= 0 && j <= i
}

func RuleSumEmpty(xs []uint64) bool { return len(xs) != 0 || Sum(xs) == 0 }

func RuleFalseIndexLast(xs []int, i int) bool {
	return i < 0 || i >= len(xs) || Index(xs, xs[i]) == i
}

// Index returns -1 when nothing matches.
func RuleFalseIndexPanics(xs []int, x int) bool { return xs[Index(xs, x)] == x }

func RuleFalseMax(xs []int) bool {
	m := 0
	for _, x := range xs {
		if x > m {
			m = x
		}
	}
	return m > 0
}

func RuleFalseLast(xs []int, i int) bool {
	m := 0
	for j := 0; j < len(xs)-1; j++ {
		if xs[j] > m {
			m = xs[j]
		}
	}
	return i < 0 || i >= len(xs) || xs[i] <= m
}

func RuleFalseIndex(xs []int) bool {
	for i := 0; i <= len(xs); i++ {
		if xs[i] == 5 {
			return true
		}
	}
	return true
}

func RuleFalseSum(xs []int) bool {
	n := 0
	for _, x := range xs {
		if x > 0 {
			n += x
		}
	}
	return n >= 0
}

// The counter wraps around before it can pass 255.
func RuleFalseCount(n uint8) bool {
	last := uint8(0)
	for i := uint8(0); i <= n; i++ {
		last = i
	}
	return last <= n
}

func RuleFalseForever(n uint8) bool {
	for i := 0; i < 300; i++ {
		if n == 200 {
			for {
			}
		}
	}
	return true
}
`

const listSource = `package pay

type Item struct {
	Name  string
	Cents int64
	Qty   int64
	Tags  []byte
	Gone  bool
}

func Contains(xs []string, s string) bool {
	for _, x := range xs {
		if x == s {
			return true
		}
	}
	return false
}

func Find(items []Item, name string) int {
	for i, it := range items {
		if it.Name == name {
			return i
		}
	}
	return -1
}

func CountGone(items []Item) int {
	n := 0
	for _, it := range items {
		if it.Gone {
			n++
		}
	}
	return n
}

func MaxCents(items []Item) int64 {
	var m int64
	for _, it := range items {
		if it.Cents > m {
			m = it.Cents
		}
	}
	return m
}

func All(set []bool) bool {
	for _, b := range set {
		if !b {
			return false
		}
	}
	return true
}

func Label(names []string, i int) string {
	if i < 0 || i >= len(names) {
		return "none"
	}
	return names[i]
}
`

const listTests = `package pay

func RuleContainsAt(xs []string, i int) bool { return i < 0 || i >= len(xs) || Contains(xs, xs[i]) }

func RuleContainsEmpty(xs []string, s string) bool { return len(xs) != 0 || !Contains(xs, s) }

func RuleFindName(items []Item, name string) bool {
	i := Find(items, name)
	return i < 0 || items[i].Name == name
}

func RuleFindAt(items []Item, i int) bool {
	if i < 0 || i >= len(items) {
		return true
	}
	j := Find(items, items[i].Name)
	return j >= 0 && j <= i
}

func RuleGoneBounded(items []Item) bool { n := CountGone(items); return n >= 0 && n <= len(items) }

func RuleMaxCents(items []Item, i int) bool {
	return i < 0 || i >= len(items) || items[i].Cents <= MaxCents(items)
}

func RuleAllAt(set []bool, i int) bool { return i < 0 || i >= len(set) || !All(set) || set[i] }

func RuleLabel(names []string, i int) bool { return len(names) != 0 || Label(names, i) == "none" }

func RuleFalseContains(xs []string, s string) bool { return len(xs) != 5 || !Contains(xs, s) }

func RuleFalseLast(items []Item, i int) bool {
	return i < 0 || i >= len(items) || Find(items, items[i].Name) == i
}

func RuleFalsePanics(items []Item, name string) bool { return items[Find(items, name)].Name == name }

func RuleFalseLabel(names []string, i int) bool { return Label(names, i) != "zqj" }

func RuleLoopNames(items []Item) bool {
	n := 0
	for i := range items {
		if items[i].Gone {
			n++
		}
	}
	return n <= len(items)
}
`

const severalSource = `package pay

type Line struct {
	SKU   string
	Qty   int64
	Price int64
	Void  bool
}

func Subtotal(lines []Line) (n int64) {
	for _, l := range lines {
		if l.Void {
			continue
		}
		n += l.Qty * l.Price
	}
	return n
}

func Small(xs []int) bool {
	for _, x := range xs {
		if x > 3 {
			return false
		}
	}
	return len(xs) > 0
}

func Index(xs []string, x string) int {
	for i := range xs {
		if xs[i] == x {
			return i
		}
	}
	return -1
}

func Contains(xs []string, x string) bool {
	for _, y := range xs {
		if y == x {
			return true
		}
	}
	return false
}

func Both(xs []string, a, b string) bool { return Contains(xs, a) && Contains(xs, b) }

func Over(xs []int, limit int) (n int) {
	for _, x := range xs {
		if x > limit {
			n++
		}
	}
	return n
}

func AtMost(xs []int, limit int) (n int) {
	for i := 0; i < len(xs); i++ {
		if xs[i] <= limit {
			n++
		}
	}
	return n
}

func Max(xs []int) (m int) {
	for i, x := range xs {
		if i == 0 || x > m {
			m = x
		}
	}
	return m
}

func Find(lines []Line, sku string) (int64, bool) {
	for _, l := range lines {
		if l.SKU == sku {
			return l.Price, true
		}
	}
	return 0, false
}
`

// A rule with a loop of its own that calls functions with loops, or one that
// calls several of them.
const severalTests = `package pay

func RuleLoopThenCall(xs []int) bool {
	want := len(xs) > 0
	for _, x := range xs {
		if x > 3 {
			want = false
		}
	}
	return Small(xs) == want
}

func RuleCallThenLoop(xs []int) bool {
	if !Small(xs) {
		return true
	}
	for i := 0; i < len(xs); i++ {
		if xs[i] > 3 {
			return false
		}
	}
	return true
}

func RuleSubtotal(lines []Line) bool {
	var want int64
	for i := range lines {
		if !lines[i].Void {
			want += lines[i].Price * lines[i].Qty
		}
	}
	return Subtotal(lines) == want
}

func RuleFind(lines []Line, sku string) bool {
	price, ok := Find(lines, sku)
	for _, l := range lines {
		if l.SKU == sku {
			return ok && price == l.Price
		}
	}
	return !ok && price == 0
}

func RuleIndexContains(xs []string, x string) bool { return (Index(xs, x) >= 0) == Contains(xs, x) }

func RuleBothOrders(xs []string, a, b string) bool { return Both(xs, a, b) == Both(xs, b, a) }

func RuleSplit(xs []int, limit int) bool { return Over(xs, limit)+AtMost(xs, limit) == len(xs) }

func RuleHigherLimit(xs []int, a, b int) bool { return a > b || Over(xs, a) >= Over(xs, b) }
`

const largestTests = `package pay

func RuleMaxIsLargest(xs []int) bool {
	m := Max(xs)
	for _, x := range xs {
		if x > m {
			return false
		}
	}
	return true
}

func RuleMaxOccurs(xs []int) bool {
	if len(xs) == 0 {
		return true
	}
	m, seen := Max(xs), false
	for _, x := range xs {
		if x == m {
			seen = true
		}
	}
	return seen
}
`

const falseSeveralTests = `package pay

// The loops agree until the first match.
func RuleFalseIndexLast(xs []string, x string) bool {
	got, last := Index(xs, x), -1
	for i, y := range xs {
		if y == x {
			last = i
		}
	}
	return got == last
}

func RuleFalseMaxOccurs(xs []int) bool {
	m, seen := Max(xs), false
	for _, x := range xs {
		if x == m {
			seen = true
		}
	}
	return seen
}

// Only the first of the two loops skips void lines.
func RuleFalseSubtotal(lines []Line) bool {
	var want int64
	for _, l := range lines {
		want += l.Price * l.Qty
	}
	return Subtotal(lines) == want
}
`

const eachSource = `package pay

func Contains(xs []int, x int) bool {
	for _, y := range xs {
		if y == x {
			return true
		}
	}
	return false
}

func Index(xs []int, x int) int {
	for i, y := range xs {
		if y == x {
			return i
		}
	}
	return -1
}

func Count(xs []int, x int) (n int) {
	for _, y := range xs {
		if y == x {
			n++
		}
	}
	return n
}

func Has(xs []string, x string) bool {
	for _, y := range xs {
		if y == x {
			return true
		}
	}
	return false
}

func Subset(xs, ys []int) bool {
	for _, x := range xs {
		if !Contains(ys, x) {
			return false
		}
	}
	return true
}
`

// Rules with a loop that calls a function with a loop for each element.
const eachTests = `package pay

func RuleContainsEach(xs []int) bool {
	ok := true
	for _, x := range xs {
		if !Contains(xs, x) {
			ok = false
		}
	}
	return ok
}

func RuleCountEach(xs []int) bool {
	for _, x := range xs {
		if Count(xs, x) < 1 {
			return false
		}
	}
	return true
}

func RuleHasEach(xs []string) bool {
	for _, x := range xs {
		if !Has(xs, x) {
			return false
		}
	}
	return true
}

func RuleSubsetSelf(xs []int) bool { return Subset(xs, xs) }

func RuleSubsetMeans(xs, ys []int) bool {
	want := true
	for _, x := range xs {
		if !Contains(ys, x) {
			want = false
		}
	}
	return Subset(xs, ys) == want
}

func RuleIndexContains(xs, ys []int) bool {
	for _, y := range ys {
		if Contains(xs, y) != (Index(xs, y) >= 0) {
			return false
		}
	}
	return true
}

func RuleFalseSubset(xs, ys []int) bool {
	for _, x := range xs {
		if !Contains(ys, x) {
			return false
		}
	}
	return true
}

func RuleFalseCountEach(xs []int) bool {
	for _, x := range xs {
		if Count(xs, x) != 1 {
			return false
		}
	}
	return true
}
`

func TestFloatLoopRules(t *testing.T) {
	proveRules(t, `package pay

func Over(xs []float64, limit float64) (n int) {
	for _, x := range xs {
		if x > limit {
			n++
		}
	}
	return n
}

func AnyNegative(xs []float64) bool {
	for _, x := range xs {
		if x < 0 {
			return true
		}
	}
	return false
}
`, `package pay

func RuleOverBounded(xs []float64, limit float64) bool { return Over(xs, limit) <= len(xs) }

func RuleAnyNegativeAt(xs []float64, i int) bool {
	return i < 0 || i >= len(xs) || AnyNegative(xs) || !(xs[i] < 0)
}
`, 2)
}

func TestCallForEachElementRules(t *testing.T) {
	proveRules(t, eachSource, eachTests, 8)
}

func TestSeveralLoopRules(t *testing.T) {
	proveRules(t, severalSource, severalTests, 8)
}

func TestLargestElementRules(t *testing.T) {
	proveRules(t, severalSource, largestTests, 2)
}

func TestFalseSeveralLoopRules(t *testing.T) {
	proveRules(t, severalSource, falseSeveralTests, 3)
}

func TestLoopRules(t *testing.T) {
	proveRules(t, loopSource, loopTests, 21)
}

func TestListRules(t *testing.T) {
	proveRules(t, listSource, listTests, 13)
}

// Functions that build a slice and return it.
const builtSource = `package pay

type Item struct {
	Name string
	N    int
}

func Dedupe(xs []int) []int {
	var out []int
	for i, x := range xs {
		if i == 0 || xs[i-1] != x {
			out = append(out, x)
		}
	}
	return out
}

func Evens(xs []int) []int {
	out := make([]int, 0, len(xs))
	for _, x := range xs {
		if x%2 == 0 {
			out = append(out, x)
		}
	}
	return out
}

func Names(items []Item) []string {
	var names []string
	for _, it := range items {
		names = append(names, it.Name)
	}
	return names
}

func Split(s string, sep byte) []string {
	var parts []string
	start := 0
	for i := 0; i < len(s); i++ {
		if s[i] == sep {
			parts = append(parts, s[start:i])
			start = i + 1
		}
	}
	return append(parts, s[start:])
}

func Pair(a, b int) []int   { return []int{a, b} }
func Marked(n int) []Item {
	out := make([]Item, 3)
	out[1].N = n
	out[1].Name = "b"
	return out
}

func Flags(n int) []bool    { return make([]bool, n) }
func Join(a, b []int) []int { return append(append([]int{}, a...), b...) }
func Items(n int) []Item    { return []Item{{Name: "a", N: n}, {}} }

func Doubled(xs []int) []int {
	out := make([]int, len(xs))
	for i, x := range xs {
		out[i] = 2 * x
	}
	return out
}

func Labels(items []Item) []string {
	out := make([]string, len(items))
	for i := range items {
		out[len(items)-1-i] = items[i].Name
	}
	return out
}

func Counts(xs []int) []int {
	out := make([]int, 2)
	for _, x := range xs {
		if x < 0 {
			out[0]++
		} else {
			out[1]++
		}
	}
	return out
}

type Cart struct {
	Items []Item
	Names []string
}

func (c *Cart) Add(it Item) { c.Items = append(c.Items, it) }

func (c *Cart) Name(names []string) {
	for _, n := range names {
		c.Names = append(c.Names, n)
	}
}

func (c Cart) Count() int { return len(c.Items) }

func AppendAll(dst, xs []int) []int {
	for _, x := range xs {
		dst = append(dst, x)
	}
	return dst
}

func Rest(xs []int) []int {
	if len(xs) == 0 {
		return nil
	}
	return xs[1:]
}

func Swapped(a, b string) []string {
	s := []string{a, b}
	s[0], s[1] = s[1], s[0]
	return s[:1]
}

type Stack struct{ Items []int }

func (s *Stack) Push(n int) { s.Items = append(s.Items, n) }

func (s *Stack) Pop() (int, bool) {
	if len(s.Items) == 0 {
		return 0, false
	}
	n := s.Items[len(s.Items)-1]
	s.Items = s.Items[:len(s.Items)-1]
	return n, true
}

func Remove(xs []int, i int) []int { return append(xs[:i], xs[i+1:]...) }

func Page(items []string, offset, limit int) []string {
	if offset < 0 || limit < 0 || offset >= len(items) {
		return nil
	}
	end := len(items)
	if limit < end-offset {
		end = offset + limit
	}
	return items[offset:end]
}
`

const builtTests = `package pay

func RuleDedupe(xs []int) bool { return len(Dedupe(xs)) <= len(xs) }

func RuleEvens(xs []int) bool { return len(Evens(xs)) <= len(xs) }

func RuleNames(items []Item) bool { return len(Names(items)) == len(items) }

func RuleSplit(s string) bool { return len(Split(s, ',')) >= 1 }

func RulePair(a, b int) bool { return len(Pair(a, b)) == 2 && Pair(a, b)[1] == b }

func RuleFlags(n uint8) bool { return len(Flags(int(n))) == int(n) }

func RuleJoin(a, b []int) bool { return len(Join(a, b)) >= len(a) }

func RuleMarked(n int) bool {
	m := Marked(n)
	return len(m) == 3 && m[1] == Item{Name: "b", N: n} && m[2] == Item{}
}

func RuleItems(n int) bool { return Items(n)[0].N == n && Items(n)[1].Name == "" }

func RuleDoubled(xs []int) bool { return len(Doubled(xs)) == len(xs) }

func RuleLabels(items []Item) bool { return len(Labels(items)) == len(items) }

func RuleCounts(xs []int) bool { return len(Counts(xs)) == 2 }

func RuleRest(xs []int) bool { return len(xs) < 2 || Rest(xs)[0] == xs[1] }

func RuleSwapped(a, b string) bool { return len(Swapped(a, b)) == 1 && Swapped(a, b)[0] == b }

func RuleCartAdd(n int) bool {
	var c Cart
	c.Add(Item{N: n})
	return c.Count() == 1 && c.Items[0].N == n
}

func RuleCartGrows(c Cart, it Item) bool {
	before := c.Count()
	c.Add(it)
	return c.Count() > before && c.Items[before] == it
}

func RuleNewCart(it Item) bool {
	c := &Cart{Names: []string{"a"}}
	c.Add(it)
	return len(c.Names) == c.Count()
}

func RuleStackPop(s Stack, n int) bool {
	s.Push(n)
	size := len(s.Items)
	top, ok := s.Pop()
	return ok && top == n && len(s.Items) == size-1
}

func RuleStackOrder(a, b int) bool {
	var s Stack
	s.Push(a)
	s.Push(b)
	x, _ := s.Pop()
	y, _ := s.Pop()
	_, more := s.Pop()
	return x == b && y == a && !more
}

func RuleRemove(xs []int, i int) bool {
	if i < 0 || i >= len(xs) {
		return true
	}
	size := len(xs)
	return len(Remove(xs, i)) == size-1
}

func RulePage(items []string, offset, limit int) bool {
	return limit < 0 || len(Page(items, offset, limit)) <= limit
}

func RuleFalsePage(items []string, offset, limit int) bool {
	return offset < 0 || limit < 1 || len(Page(items, offset, limit)) > 0
}

func RuleFalseStack(s Stack, n int) bool {
	s.Pop()
	s.Push(n)
	return len(s.Items) != 3
}

func RuleAppendAll(dst, xs []int) bool { return len(AppendAll(dst, xs)) >= len(dst) }

func RuleFalseCartAdd(c Cart, it Item) bool {
	c.Add(it)
	return c.Items[0] == it
}

func RuleFalseDoubled(xs []int) bool { return len(xs) == 0 || Doubled(xs)[0] == xs[0] }

func RuleFalseRest(xs []int) bool { return len(Rest(xs)) < len(xs) }

func RuleFalseEvens(xs []int) bool { return len(Evens(xs)) != 5 }

func RuleFalseSplit(s string) bool { return len(Split(s, ',')) <= 9 }

func RuleFalseFlags(n int) bool { return n != -1<<40 || len(Flags(n)) == 0 }
`

func TestBuiltSliceRules(t *testing.T) {
	proveRules(t, builtSource, builtTests, 30)
}

// A rule that only takes long is not broken, but one that never ends is.
func TestSlowLoopRules(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean is not installed")
	}
	dir := t.TempDir()
	t.Chdir(dir)
	t.Setenv("GOWORK", "off")
	for name, source := range map[string]string{
		"go.mod": "module example.org/slow\n\ngo 1.26\n", "slow.go": "package slow\n",
		"slow_test.go": `package slow

func RuleSlow(n int) bool {
	for n > 0 {
		n--
	}
	return n <= 0
}

func RuleStuck(n int) bool {
	for n > 0 {
	}
	return n <= 0
}
`,
	} {
		if err := os.WriteFile(name, []byte(source), 0644); err != nil {
			t.Fatal(err)
		}
	}
	report, _, err := verifyRules(dir, []string{"./..."}, nil)
	if err == nil {
		t.Fatal("a loop that never ends passed")
	}
	rules := report.(provedReport).Rules
	if len(rules) != 2 {
		t.Fatal(err)
	}
	for _, r := range rules {
		switch r.Name {
		case "RuleSlow":
			if r.Status != ruleProved || !strings.Contains(r.Warnings[len(r.Warnings)-1].Message, "did not finish within 5s") {
				t.Errorf("%+v", r)
			}
		case "RuleStuck":
			if r.Status != ruleBroken || !r.Failure.Hung || r.Reason != nil {
				t.Errorf("%+v", r)
			}
		}
	}
}
