package shop

import (
	"math"
	"strings"
	"time"
)

func RuleCancelledIsFinal(to Status) bool { return !CanTransition(Cancelled, to) }
func RuleShippedOnlyFromPaid(from Status) bool {
	return !CanTransition(from, Shipped) || from == Paid
}
func RuleClosedNotEditable(s State) bool { return !s.CanEdit() || s == Open }
func RuleOtherOrgCannotView(u User, d Doc) bool {
	return u.OrgID == d.OrgID || d.Public || !CanView(u, d)
}
func RuleDiscountInRange(cents int32, percent int64) bool {
	if cents < 0 {
		return true
	}
	d := Discount(int64(cents), percent)
	return d >= 0 && d <= int64(cents)
}
func RuleWithdrawNeverNegative(bal, n int64) bool {
	a := Account{bal}
	_ = a.Withdraw(n)
	return bal < 0 || a.Balance >= 0
}
func RuleTakeNeverNegative(bal, n int64) bool {
	a := Account{bal}
	a.Take(n)
	return bal < 0 || a.Balance >= 0
}
func RuleInStockMeansAll(quantities []int) bool {
	want := len(quantities) > 0
	for _, q := range quantities {
		if q <= 0 {
			want = false
		}
	}
	return InStock(quantities) == want
}
func RuleTotalNonNegative(items []Item) bool {
	for _, i := range items {
		if i.Cents < 0 || i.Qty < 0 || i.Cents > 1000 || i.Qty > 1000 {
			return true
		}
	}
	return Total(items) >= 0
}
func RuleSumEmpty(xs []uint64) bool { return len(xs) != 0 || Sum(xs) == 0 }
func RuleContainsFirst(xs []string) bool {
	return len(xs) == 0 || Contains(xs, xs[0])
}
func RuleSameLinesLength(a, b []string) bool {
	return !SameLines(a, b) || len(a) == len(b)
}
func RuleSameLinesSymmetric(a, b []string) bool { return SameLines(a, b) == SameLines(b, a) }
func RuleBackoffCapped(attempt int) bool        { return Backoff(attempt) <= 30*time.Second }
func RulePageInBounds(total, size, page int) bool {
	if total < 0 {
		return true
	}
	s, e := Page(total, size, page)
	return 0 <= s && s <= e && e <= total
}
func RuleExpiredAtDeadline(t time.Time) bool { return Expired(t, t) }
func RuleValidPort(p int) bool               { return (ValidatePort(p) == nil) == (p >= 1 && p <= 65535) }
func RuleParsePort(p int) bool {
	v, err := ParsePort(p)
	return err != nil || int(v) == p
}
func RuleAllowKeepsLimit(max, used, n int) bool {
	if used < 0 || max < used {
		return true
	}
	l := Limiter{Max: max, Used: used}
	l.Allow(n)
	return l.Used <= l.Max && l.Used >= used
}

func RuleTakeViaPointer(a *Account, n int64) bool {
	return a == nil || a.Balance < 0 || !a.Take(n) || a.Balance >= 0
}
func RuleTakeLiteralPtr(bal, n int64) bool {
	a := &Account{Balance: bal}
	ok := a.Take(n)
	return !ok || a.Balance == bal-n
}
func RuleTakeParam(a Account, n int64) bool {
	before := a.Balance
	return !a.Take(n) || a.Balance == before-n
}
func RuleRemaining(l Limiter) bool { return l.Remaining() == l.Max-l.Used }
func RuleUserLocal(id string, admin bool) bool {
	u := User{ID: id, Admin: admin}
	return CanView(u, Doc{Owner: id})
}
func RuleNewAccountInCredit(opening, n int64) bool {
	a := NewAccount(opening)
	a.Take(n)
	return a.Balance >= 0
}
func RuleOpenAccountInCredit(opening int64) bool {
	a, err := OpenAccount(opening)
	return err != nil || a.Balance == opening
}
func RuleNewLimiterIsFree(max int) bool {
	l := NewLimiter(max)
	return l.Remaining() == max
}
func RuleDedupeShortens(xs []int) bool { return len(Dedupe(xs)) <= len(xs) }
func RuleEvensShortens(xs []int) bool  { return len(Evens(xs)) <= len(xs) }
func RuleWithTaxLength(prices []int) bool {
	return len(WithTax(prices)) == len(prices)
}
func RuleDequeue(queue []string) bool {
	first, rest := Dequeue(queue)
	return len(queue) < 2 || first == queue[0] && len(rest) == len(queue)-1 && rest[0] == queue[1]
}
func RuleCartAdd(s string) bool {
	var c Cart
	c.Add(s)
	return c.Count() == 1
}
func RuleUndoLast(first, second string) bool {
	var u Undo
	u.Do(first)
	u.Do(second)
	last, _ := u.Undo()
	next, _ := u.Undo()
	_, more := u.Undo()
	return last == second && next == first && !more
}
func RuleRolesHasFirst(r Roles) bool { return len(r) == 0 || r.Has(r[0]) }
func RuleShelfShortens(label string) bool {
	aisle, shelf, ok := Shelf(label)
	return !ok || len(aisle)+len(shelf) == len(label)-1
}
func RuleSeatsInside(s Seats, n uint64) bool {
	return !s.Taken(n) || n>>6 < uint64(len(s.words))
}
func RuleSeatTaken(a, b uint64) bool {
	if a >= 128 || b >= 128 {
		return true
	}
	s := NewSeats(2)
	s.Take(a)
	return s.Taken(b) == (a == b)
}
func RuleSeatFreed(s Seats, a, b uint64) bool {
	if a>>6 >= uint64(len(s.words)) {
		return true
	}
	taken := s.Taken(b)
	s.Free(a)
	return s.Taken(b) == (taken && a != b)
}
func RuleSellKeepsOthers(s Stock, i, j, n int) bool {
	if j < 0 || j >= len(s.Lines) || i == j {
		return true
	}
	old := s.Lines[j]
	s.Sell(i, n)
	return s.Lines[j] == old
}
func RuleSellNotNegative(s Stock, i, n int) bool {
	return !s.Sell(i, n) || s.Lines[i].Count >= 0
}
func RuleStockFits(s Stock, most int) bool {
	s.Limit(most)
	for _, l := range s.Lines {
		if l.Count > most {
			return false
		}
	}
	return true
}
func RuleHalfPrice(cents []int32, i int) bool {
	half := HalfPrices(cents)
	return i < 0 || i >= len(cents) || cents[i] < 0 || half[i] >= 0 && half[i] <= cents[i]
}
func RuleScannerNext(data []byte) bool {
	s := Scanner{Data: data}
	b, ok := s.Next()
	return ok == (len(data) > 0) && (!ok || b == data[0] && s.Pos == 1)
}

func RuleLimitNotNegative(plan string) bool { return Limit(plan) >= 0 }
func RuleRetryStops(n int) bool             { return !CanRetry(n) || n < 5 }

func RuleAllowed(p string) bool                       { return !Allowed(nil, p) }
func RuleAllowedMap(m map[string]bool, p string) bool { return Allowed(m, p) == m[p] }
func RuleDebugIsOptIn(env map[string]string) bool {
	return env["DEBUG"] == "1" || !LoadSettings(env).Debug
}
func RuleDefaultPort(env map[string]string) bool {
	_, set := env["PORT"]
	return set || LoadSettings(env).Port == "8080"
}

func RuleClampInRange(x, low, high float64) bool {
	if math.IsNaN(x) || !(low <= high) {
		return true
	}
	y := Clamp(x, low, high)
	return low <= y && y <= high
}
func RuleClampBelowHigh(x, low, high float64) bool {
	return !(low <= high) || Clamp(x, low, high) <= high
}
func RuleHalfOffNotMore(price float64) bool { return !(price >= 0) || HalfOff(price) <= price }
func RuleSalePriceNotNegative(price, rate float64) bool {
	return !(price >= 0 && price < 1e9 && rate >= 0 && rate <= 1) || SalePrice(price, rate) >= 0
}
func RuleSalePriceBelowPrice(price, rate float64) bool {
	return !(price > 0 && price < 1e9 && rate > 0 && rate <= 1) || SalePrice(price, rate) < price
}
func RulePercentInRange(done, total int) bool {
	p := Percent(done, total)
	return 0 <= p && p <= 100
}
func RuleNilPlanHasNoSeats(p *Plan) bool { return p != nil || p.GetSeats() == 0 }
func RuleRoomIsBelowQuota(p *Plan, used int) bool {
	return !HasRoom(p, used) || used < p.GetQuota().GetMax()
}
func RulePlanKeepsQuota(name string, max int) bool {
	p := &Plan{Name: name, Quota: &Quota{Max: max}}
	return p.GetQuota().GetMax() == max
}
func RuleDisplayNameNotEmpty(name string) bool { return DisplayName(name) != "" }

func RuleCheckQuantity(n int) bool { return (CheckQuantity(n) == nil) == (n >= 1 && n <= 99) }
func RuleParseQuantity(text string) bool {
	n, err := ParseQuantity(text)
	return err != nil || n >= 1 && n <= 99
}
func RuleLinkSchemeClean(link string) bool { return !strings.Contains(LinkScheme(link), "://") }

func RuleEmptyCodeInvalid(code string) bool { return code != "" || !ValidCode(code) }
func RuleEmptyMessageFails(data []byte) bool {
	_, err := ReadID(data)
	return len(data) != 0 || err != nil
}
func RuleCodeCountsEach(code string) bool {
	var c CodeCheck
	for i := 0; i < len(code); i++ {
		c.Add(code[i])
	}
	return c.Bad || c.Digits+c.Letters == len(code)
}
func RuleWishAdded(w Wishlist, item string) bool {
	w.Add(item)
	return w.Has(item)
}
func RuleTrailLast(t Trail, step int) bool {
	t.Push(step)
	got, ok := t.Pop()
	return ok && got == step
}

func RuleFlagWins(flag, env string) bool {
	return flag == "" || FirstSet(flag, env, "main") == flag
}
func RuleQueueSize(name string, size int) bool {
	_, n := NewQueue(name, size)
	return n > 0 && (size <= 0 || n == size)
}
func RuleQueueDefault(name string) bool {
	_, n := NewQueue(name)
	return n == 16
}

func RuleValidStock(stock map[string]int, item string) bool {
	return !ValidStock(stock) || stock[item] >= 0
}
func RuleBusiestHour(orders map[uint8]int, hour uint8) bool {
	return orders[hour] <= BusiestHour(orders)
}

func RuleOwnerIsSet(d Deploy) bool { return d.Owner() != "" }
func RuleProductionScale(d Deploy, n int) bool {
	d.Scale(n)
	return d.Labels["env"] != "production" || d.Replicas >= 2
}
func RuleNoLabels(name string) bool {
	d := Deploy{Name: name}
	return !d.IsProduction() && d.Owner() == "nobody"
}
func RuleNewDeploy(name, env string) bool {
	return NewDeploy(name, env).IsProduction() == (env == "production")
}
func RuleRegionIsSet(d *Deploy) bool { return Region(d) != "" }
func RuleEmptyPackNoChange(p Parcel, grams int) bool {
	before := p
	pack(&p, 0, grams)
	return p == before
}
func RuleEmptyStampFails(data []byte) bool {
	_, err := ReadStamp(data)
	return len(data) != 0 || err != nil
}
func RuleEmptySearchMatches(price int, category string) bool {
	return Search{}.Matches(price, category)
}
func RuleSearchKeepsMaxPrice(s Search, price int, category string) bool {
	return s.MaxPrice == nil || price <= *s.MaxPrice || !s.Matches(price, category)
}
func RulePageSizeInRange(size *int) bool {
	n := PageSize(size)
	return n >= 1 && n <= 100
}
func RuleFoundUserHasID(users []*User, id string) bool {
	u := FindUser(users, id)
	return u == nil || u.ID == id
}
func RuleCheapestIsLowest(items []Item) bool {
	best := Cheapest(items)
	for _, it := range items {
		if best == nil || it.Cents < best.Cents {
			return false
		}
	}
	return true
}
func RuleGetUserOrError(d Directory, id string) bool {
	u, err := d.Get(id)
	if err != nil {
		return u == nil
	}
	return u != nil && u.ID == id
}
func RuleOrderLabelPrefix(id int) bool { return strings.HasPrefix(OrderLabel(id), "order-") }
func RuleSizeUnitNoDigit(size string) bool {
	unit := SizeUnit(size)
	return unit == "" || unit[0] < '0' || unit[0] > '9'
}
func RuleMustWarehouse(code string) bool { return code == "" || MustWarehouse(code) == code }
func RuleShelfHeight(cm int) bool        { return cm < 10 || cm > 300 || SetShelfHeight(cm) == cm }
func RuleShelfHeightChecked(cm int) bool { return SetShelfHeight(cm) >= 10 }
func RuleCacheKeyPrefix(tenant, name string) bool {
	return strings.HasPrefix(CacheKey(tenant, name), tenant+":")
}
func RuleCacheKeyDistinct(a, b, c, d string) bool {
	return a == c && b == d || CacheKey(a, b) != CacheKey(c, d)
}
func RuleInvoiceDistinct(year uint16, a, b int) bool {
	return a == b || InvoiceNumber(year, a) != InvoiceNumber(year, b)
}

func RuleSpotKeysDiffer(a, b Spot) bool    { return a == b || a.Key() != b.Key() }
func RuleSpotSpreadDiffers(a, b Spot) bool { return a == b || a.Spread() != b.Spread() }
func RuleChecksumSeesByte(sum uint64, a, b byte) bool {
	return a == b || Checksum(sum, a) != Checksum(sum, b)
}
func RuleOrderLabelsDiffer(a, b int) bool      { return a == b || OrderLabel(a) != OrderLabel(b) }
func RulePhotoNameHasNoSlash(path string) bool { return !strings.Contains(PhotoName(path), "/") }

func RuleSellableHasStock(lines []Line) bool {
	for _, l := range Sellable(lines) {
		if l.Count <= 0 {
			return false
		}
	}
	return true
}

func RuleCountsInOrder(lines []Line) bool {
	counts := Counts(lines)
	for i, l := range lines {
		if counts[i] != l.Count {
			return false
		}
	}
	return true
}
