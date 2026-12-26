// Package shop is a small service whose rules measure what vergo verify can
// prove. It is written the way people write such code, not to suit Vergo, and
// Page has a real overflow bug. Change it only to add a rule.
package shop

import (
	"bytes"
	"errors"
	"fmt"
	"io"
	"strconv"
	"strings"
	"time"
)

type Status string

const (
	Pending   Status = "pending"
	Paid      Status = "paid"
	Shipped   Status = "shipped"
	Cancelled Status = "cancelled"
)

func CanTransition(from, to Status) bool {
	switch from {
	case Pending:
		return to == Paid || to == Cancelled
	case Paid:
		return to == Shipped || to == Cancelled
	}
	return false
}

type State int

const (
	Open State = iota
	Closed
	Archived
)

func (s State) CanEdit() bool { return s == Open }

type User struct {
	ID    string
	Admin bool
	OrgID string
}
type Doc struct {
	Owner  string
	OrgID  string
	Public bool
}

func CanView(u User, d Doc) bool {
	return d.Public || (u.OrgID == d.OrgID && (u.Admin || u.ID == d.Owner))
}

func Discount(cents, percent int64) int64 {
	if percent < 0 {
		percent = 0
	}
	if percent > 100 {
		percent = 100
	}
	return cents - cents*percent/100
}

var ErrInsufficient = errors.New("insufficient funds")

type Account struct{ Balance int64 }

func NewAccount(opening int64) *Account {
	if opening < 0 {
		opening = 0
	}
	return &Account{Balance: opening}
}

func OpenAccount(opening int64) (*Account, error) {
	if opening < 0 {
		return nil, fmt.Errorf("bad opening balance %d", opening)
	}
	return &Account{Balance: opening}, nil
}

func (a *Account) Withdraw(n int64) error {
	if n <= 0 {
		return fmt.Errorf("bad amount %d", n)
	}
	if n > a.Balance {
		return ErrInsufficient
	}
	a.Balance -= n
	return nil
}

func (a *Account) Take(n int64) bool {
	if n <= 0 || n > a.Balance {
		return false
	}
	a.Balance -= n
	return true
}

type Item struct {
	Cents int64
	Qty   int64
}

func Total(items []Item) int64 {
	var t int64
	for _, i := range items {
		t += i.Cents * i.Qty
	}
	return t
}

func Sum(xs []uint64) uint64 {
	var t uint64
	for _, x := range xs {
		t += x
	}
	return t
}

// InStock is true if there are items and none has run out.
func InStock(quantities []int) bool {
	for _, q := range quantities {
		if q <= 0 {
			return false
		}
	}
	return len(quantities) > 0
}

// SameLines is true if two orders list the same products in the same order.
func SameLines(a, b []string) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

func DisplayName(name string) string {
	name = strings.TrimSpace(name)
	if name == "" {
		return "guest"
	}
	return name
}

// A QuantityError reports a quantity that the shop does not sell.
type QuantityError struct{ Quantity, Max int }

func (e *QuantityError) Error() string {
	return fmt.Sprintf("quantity %d is not between 1 and %d", e.Quantity, e.Max)
}

func CheckQuantity(n int) error {
	if n < 1 || n > 99 {
		return &QuantityError{Quantity: n, Max: 99}
	}
	return nil
}

func ParseQuantity(text string) (int, error) {
	n, err := strconv.Atoi(text)
	if err != nil {
		return 0, err
	}
	return n, CheckQuantity(n)
}

func Contains(xs []string, s string) bool {
	for _, x := range xs {
		if x == s {
			return true
		}
	}
	return false
}

func Backoff(attempt int) time.Duration {
	d := 100 * time.Millisecond
	for i := 0; i < attempt; i++ {
		d *= 2
		if d > 30*time.Second {
			return 30 * time.Second
		}
	}
	return d
}

func Page(total, size, page int) (start, end int) {
	if size <= 0 || page < 0 {
		return 0, 0
	}
	start = page * size
	if start > total {
		start = total
	}
	end = start + size
	if end > total {
		end = total
	}
	return
}

func Expired(now, exp time.Time) bool { return !now.Before(exp) }

func ValidatePort(p int) error {
	if p < 1 || p > 65535 {
		return errors.New("port out of range")
	}
	return nil
}
func ParsePort(p int) (uint16, error) {
	if err := ValidatePort(p); err != nil {
		return 0, fmt.Errorf("parse: %w", err)
	}
	return uint16(p), nil
}

type Limiter struct {
	Max, Used int
	names     map[string]int
}

func NewLimiter(max int) *Limiter {
	return &Limiter{Max: max, names: map[string]int{}}
}

func (l *Limiter) Allow(n int) bool {
	if n < 0 || n > l.Max-l.Used {
		return false
	}
	l.Used += n
	return true
}
func (l *Limiter) Remaining() int { return l.Max - l.Used }

// Dedupe drops the repeats from a sorted slice.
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

// WithTax fills a slice of the same length.
func WithTax(prices []int) []int {
	out := make([]int, len(prices))
	for i, p := range prices {
		out[i] = p + p/10
	}
	return out
}

// Dequeue takes the first name off the queue.
func Dequeue(queue []string) (first string, rest []string) {
	if len(queue) == 0 {
		return "", nil
	}
	return queue[0], queue[1:]
}

type Cart struct{ Items []string }

func (c *Cart) Add(s string) { c.Items = append(c.Items, s) }
func (c *Cart) Count() int   { return len(c.Items) }

type Undo struct{ steps []string }

func (u *Undo) Do(step string) { u.steps = append(u.steps, step) }

// Undo takes back the last step.
func (u *Undo) Undo() (string, bool) {
	if len(u.steps) == 0 {
		return "", false
	}
	last := u.steps[len(u.steps)-1]
	u.steps = u.steps[:len(u.steps)-1]
	return last, true
}

type Roles []string

func (r Roles) Has(x string) bool {
	for _, v := range r {
		if v == x {
			return true
		}
	}
	return false
}

// Shelf reads a label such as "aisle 4:top".
func Shelf(label string) (aisle, shelf string, ok bool) {
	parts := strings.Split(label, ":")
	if len(parts) != 2 {
		return "", "", false
	}
	return parts[0], parts[1], true
}

// Seats is a bit set of the seats that are taken.
type Seats struct{ words []uint64 }

func (s Seats) Taken(n uint64) bool {
	w := n >> 6
	return w < uint64(len(s.words)) && s.words[w]&(1<<(n&63)) != 0
}

func NewSeats(rows int) *Seats { return &Seats{words: make([]uint64, rows)} }
func (s *Seats) Take(n uint64) { s.words[n>>6] |= 1 << (n & 63) }
func (s *Seats) Free(n uint64) { s.words[n>>6] &^= 1 << (n & 63) }

// Line is how many of one product are on the shelf.
type Line struct {
	Product string
	Count   int
}

type Stock struct {
	Lines []Line
	Sales int
}

// Sell takes n products off line i, if there are enough.
func (s *Stock) Sell(i, n int) bool {
	if i < 0 || i >= len(s.Lines) || n < 0 || n > s.Lines[i].Count {
		return false
	}
	s.Lines[i].Count -= n
	s.Sales++
	return true
}

// Limit takes away what does not fit on the shelf.
func (s *Stock) Limit(most int) {
	for i := range s.Lines {
		if s.Lines[i].Count > most {
			s.Lines[i].Count = most
		}
	}
}

// HalfPrices returns half of every price, rounded down.
func HalfPrices(cents []int32) []int32 {
	half := make([]int32, len(cents))
	for i, c := range cents {
		half[i] = c / 2
	}
	return half
}

// Scanner reads a barcode one byte at a time.
type Scanner struct {
	Data []byte
	Pos  int64
}

func (s *Scanner) Next() (byte, bool) {
	if s.Pos < 0 || s.Pos >= int64(len(s.Data)) {
		return 0, false
	}
	b := s.Data[s.Pos]
	s.Pos++
	return b, true
}

// FirstSet returns the first value that is not empty, as for a flag, a setting
// and a default.
func FirstSet(values ...string) string {
	for _, v := range values {
		if v != "" {
			return v
		}
	}
	return ""
}

func NewQueue(name string, size ...int) (string, int) {
	if len(size) > 0 && size[0] > 0 {
		return name, size[0]
	}
	return name, 16
}

var limits = map[string]int{"free": 10, "pro": 100}

func Limit(plan string) int { return limits[plan] }

var maxRetries = 5

func CanRetry(n int) bool { return n < maxRetries }

// LinkScheme is what comes before "://" in a link, or "https" without one.
func LinkScheme(link string) string {
	if scheme, _, ok := strings.Cut(link, "://"); ok {
		return scheme
	}
	return "https"
}

func Allowed(perms map[string]bool, p string) bool { return perms[p] }

type Settings struct {
	Debug bool
	Port  string
}

func LoadSettings(env map[string]string) Settings {
	s := Settings{Debug: env["DEBUG"] == "1", Port: "8080"}
	if port, ok := env["PORT"]; ok {
		s.Port = port
	}
	return s
}

// Clamp, HalfOff, SalePrice and Percent work on floating-point numbers.
func Clamp(x, low, high float64) float64 {
	if x < low {
		return low
	}
	if x > high {
		return high
	}
	return x
}
func HalfOff(price float64) float64         { return price * 0.5 }
func SalePrice(price, rate float64) float64 { return price - price*rate }
func Percent(done, total int) int {
	if total <= 0 || done < 0 || done > total {
		return 0
	}
	return int(float64(done) / float64(total) * 100)
}

// Quota limits a plan. A missing quota or plan is a nil pointer.
type Quota struct {
	Max   int
	Notes map[string]string
}

type Plan struct {
	Name  string
	Seats int
	Quota *Quota
}

func (p *Plan) GetSeats() int {
	if p != nil {
		return p.Seats
	}
	return 0
}

func (p *Plan) GetQuota() *Quota {
	if p != nil {
		return p.Quota
	}
	return nil
}

func (q *Quota) GetMax() int {
	if q != nil {
		return q.Max
	}
	return 0
}

func HasRoom(p *Plan, used int) bool {
	return p != nil && p.Quota != nil && used < p.Quota.Max
}

// CodeCheck collects what a coupon code contains.
type CodeCheck struct {
	Digits, Letters int
	Bad             bool
}

func (c *CodeCheck) Add(b byte) {
	switch {
	case '0' <= b && b <= '9':
		c.Digits++
	case 'A' <= b && b <= 'Z':
		c.Letters++
	default:
		c.Bad = true
	}
}

func (c *CodeCheck) OK() bool { return !c.Bad && c.Digits > 0 && c.Letters > 0 }

func ValidCode(code string) bool {
	var c CodeCheck
	for i := 0; i < len(code); i++ {
		c.Add(code[i])
	}
	return c.OK()
}

// ReadID decodes an order number from the start of a message.
func ReadID(data []byte) (uint64, error) {
	r := bytes.NewReader(data)
	var id uint64
	for shift := uint(0); shift < 64; shift += 7 {
		b, err := r.ReadByte()
		if err != nil {
			return 0, err
		}
		id |= uint64(b&0x7f) << shift
		if b < 0x80 {
			return id, nil
		}
	}
	return 0, errors.New("order number is too long")
}

// Wishlist holds each item once.
type Wishlist []string

func (w *Wishlist) Add(item string) {
	if !w.Has(item) {
		*w = append(*w, item)
	}
}

func (w *Wishlist) Has(item string) bool {
	for _, x := range *w {
		if x == item {
			return true
		}
	}
	return false
}

// Trail is a stack of steps.
type Trail []int

func (t *Trail) Push(step int) { *t = append(*t, step) }

func (t *Trail) Pop() (int, bool) {
	if len(*t) == 0 {
		return 0, false
	}
	last := len(*t) - 1
	step := (*t)[last]
	*t = (*t)[:last]
	return step, true
}

// ValidStock reports whether no item has a negative count.
func ValidStock(stock map[string]int) bool {
	for _, n := range stock {
		if n < 0 {
			return false
		}
	}
	return true
}

// BusiestHour returns the most orders of any hour.
func BusiestHour(orders map[uint8]int) int {
	most := 0
	for _, n := range orders {
		if n > most {
			most = n
		}
	}
	return most
}

type Deploy struct {
	Name     string
	Replicas int
	Labels   map[string]string
}

func (d *Deploy) IsProduction() bool { return d.Labels["env"] == "production" }

func (d *Deploy) Owner() string {
	if owner, ok := d.Labels["owner"]; ok && owner != "" {
		return owner
	}
	return "nobody"
}

// Scale changes the number of replicas. Production keeps at least two.
func (d *Deploy) Scale(n int) {
	if d.IsProduction() && n < 2 {
		n = 2
	}
	d.Replicas = n
}

func NewDeploy(name, env string) *Deploy {
	return &Deploy{Name: name, Replicas: 2, Labels: map[string]string{"env": env}}
}

// Region is "global" for a missing deployment and for one without a region.
func Region(d *Deploy) string {
	if d == nil || d.Labels["region"] == "" {
		return "global"
	}
	return d.Labels["region"]
}

// Parcel is a box that helpers fill.
type Parcel struct{ Items, Grams int }

func pack(p *Parcel, items, grams int) {
	if items <= 0 || grams < 0 {
		return
	}
	p.Items += items
	p.Grams += grams
}

// Stamp says which shop took an order.
type Stamp struct{ Shop, Order uint64 }

func readNumber(r io.ByteReader) (uint64, error) {
	var x uint64
	for shift := uint(0); shift < 64; shift += 7 {
		b, err := r.ReadByte()
		if err != nil {
			return 0, err
		}
		x |= uint64(b&0x7f) << shift
		if b < 0x80 {
			return x, nil
		}
	}
	return 0, errors.New("number is too long")
}

// ReadStamp decodes a stamp from the start of a message.
func ReadStamp(data []byte) (Stamp, error) {
	r := bytes.NewReader(data)
	shop, err := readNumber(r)
	if err != nil {
		return Stamp{}, err
	}
	order, err := readNumber(r)
	return Stamp{shop, order}, err
}

// Search holds the choices of a customer. A nil field means no choice.
type Search struct {
	MinPrice, MaxPrice *int
	Category           *string
}

func (s Search) Matches(price int, category string) bool {
	if s.MinPrice != nil && price < *s.MinPrice {
		return false
	}
	if s.MaxPrice != nil && price > *s.MaxPrice {
		return false
	}
	return s.Category == nil || *s.Category == category
}

// PageSize reads an optional page size and keeps it in range.
func PageSize(size *int) int {
	if size == nil {
		return 20
	}
	return min(max(*size, 1), 100)
}

// FindUser returns the user with an ID, or nil.
func FindUser(users []*User, id string) *User {
	for _, u := range users {
		if u != nil && u.ID == id {
			return u
		}
	}
	return nil
}

// Cheapest returns nil for an empty list.
func Cheapest(items []Item) *Item {
	var best *Item
	for i := range items {
		if best == nil || items[i].Cents < best.Cents {
			best = &items[i]
		}
	}
	return best
}

type Directory struct{ users []User }

var ErrNoUser = errors.New("no such user")

func (d *Directory) Get(id string) (*User, error) {
	for i, u := range d.users {
		if u.ID == id {
			return &d.users[i], nil
		}
	}
	return nil, ErrNoUser
}

// OrderLabel is the text on a parcel.
func OrderLabel(id int) string { return "order-" + strconv.Itoa(id) }

// SizeUnit returns the unit of a size such as "12cm".
func SizeUnit(size string) string { return strings.TrimLeft(size, "0123456789") }

// MustWarehouse is for codes from the configuration, which are always set.
func MustWarehouse(code string) string {
	if code == "" {
		panic(fmt.Sprintf("bad warehouse %q", code))
	}
	return code
}

// CacheKey joins two names. A name that has a colon can make two keys equal.
func CacheKey(tenant, name string) string { return fmt.Sprintf("%s:%s", tenant, name) }

func InvoiceNumber(year uint16, id int) string { return fmt.Sprintf("%d-%d", year, id) }

// SetShelfHeight panics for a height that no shelf has.
func SetShelfHeight(cm int) int {
	if cm < 10 || cm > 300 {
		panic(fmt.Errorf("no shelf is %d cm high", cm))
	}
	return cm
}

// Spot is a place in the warehouse.
type Spot struct{ Aisle, Slot uint32 }

// Key packs the place into one word.
func (s Spot) Key() uint64 { return uint64(s.Aisle)<<32 | uint64(s.Slot) }

// Spread makes keys that are close to each other differ in many bits.
func (s Spot) Spread() uint64 {
	k := s.Key()
	k ^= k >> 33
	k *= 0xff51afd7ed558ccd
	k ^= k >> 33
	return k
}

// Checksum adds one byte to a checksum.
func Checksum(sum uint64, b byte) uint64 { return (sum ^ uint64(b)) * 0x100000001b3 }

// PhotoName is the last part of the path of a photo.
func PhotoName(path string) string {
	if i := strings.LastIndexByte(path, '/'); i >= 0 {
		return path[i+1:]
	}
	return path
}

// Sellable returns the lines that have something in stock.
func Sellable(lines []Line) []Line {
	var out []Line
	for _, l := range lines {
		if l.Count > 0 {
			out = append(out, l)
		}
	}
	return out
}

// Counts returns the number of items on each line, in the same order.
func Counts(lines []Line) []int {
	var out []int
	for _, l := range lines {
		out = append(out, l.Count)
	}
	return out
}
