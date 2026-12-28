package rings

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"maps"
	"math"
	"net/url"
	"path"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"
)

type Role string

const (
	Admin  Role = "admin"
	Viewer Role = "viewer"
)

type User struct {
	ID    int
	Role  Role
	Tags  []string
	Attrs map[string]string
}

// Permissions.
var grants = map[Role][]string{Admin: {"read", "write"}, Viewer: {"read"}}

func Can(r Role, action string) bool { return slices.Contains(grants[r], action) }
func (r Role) Valid() bool {
	switch r {
	case Admin, Viewer:
		return true
	}
	return false
}

// Order state machine.
type State int

const (
	New State = iota
	Paid
	Shipped
	Cancelled
)

var next = map[State][]State{New: {Paid, Cancelled}, Paid: {Shipped, Cancelled}}

type Order struct {
	State State
	Lines []Line
	Paid  *time.Time
}
type Line struct {
	SKU        string
	Qty, Cents int
}

func (o *Order) Move(to State) error {
	if !slices.Contains(next[o.State], to) {
		return fmt.Errorf("cannot move from %d to %d", o.State, to)
	}
	o.State = to
	return nil
}
func (o Order) Total() int {
	t := 0
	for _, l := range o.Lines {
		t += l.Qty * l.Cents
	}
	return t
}
func (o *Order) Add(l Line) {
	for i := range o.Lines {
		if o.Lines[i].SKU == l.SKU {
			o.Lines[i].Qty += l.Qty
			return
		}
	}
	o.Lines = append(o.Lines, l)
}

// Pagination and grouping.
func Page[T any](xs []T, page, size int) []T {
	if page < 1 || size < 1 {
		return nil
	}
	start := (page - 1) * size
	if start >= len(xs) {
		return nil
	}
	return xs[start:min(start+size, len(xs))]
}
func PageUsers(us []User, p, n int) []User { return Page(us, p, n) }
func ByRole(us []User) map[Role][]User {
	m := make(map[Role][]User)
	for _, u := range us {
		m[u.Role] = append(m[u.Role], u)
	}
	return m
}
func SumBySKU(ls []Line) map[string]int {
	m := map[string]int{}
	for _, l := range ls {
		m[l.SKU] += l.Qty
	}
	return m
}
func Keys(m map[string]int) []string { return slices.Sorted(maps.Keys(m)) }
func Merge(a, b map[string]string) map[string]string {
	out := maps.Clone(a)
	if out == nil {
		out = map[string]string{}
	}
	for k, v := range b {
		out[k] = v
	}
	return out
}

// Parsing.
func ParseHostPort(s string) (string, int, error) {
	h, p, ok := strings.Cut(s, ":")
	if !ok || h == "" {
		return "", 0, errors.New("missing host")
	}
	n, err := strconv.Atoi(p)
	if err != nil || n < 1 || n > 65535 {
		return "", 0, fmt.Errorf("bad port %q", p)
	}
	return h, n, nil
}
func ParseKV(s string) (map[string]string, error) {
	out := map[string]string{}
	for _, part := range strings.Split(s, ",") {
		k, v, ok := strings.Cut(part, "=")
		if !ok {
			return nil, errors.New("bad pair")
		}
		out[k] = v
	}
	return out, nil
}
func ParseTTL(s string) (time.Duration, error) { return time.ParseDuration(s) }
func SafePath(p string) string                 { return path.Clean("/" + p) }
func HostOf(raw string) string {
	u, err := url.Parse(raw)
	if err != nil {
		return ""
	}
	return u.Host
}
func Decode(b []byte) (User, error) { var u User; err := json.Unmarshal(b, &u); return u, err }

// Numbers.
func Percent(part, whole int) int {
	if whole == 0 {
		return 0
	}
	return int(math.Round(float64(part) / float64(whole) * 100))
}
func AddSafe(a, b int) (int, bool) { c := a + b; return c, (c > a) == (b > 0) }
func Split(total, n int) []int {
	out := make([]int, n)
	for i := range out {
		out[i] = total / n
		if i < total%n {
			out[i]++
		}
	}
	return out
}

// Caches, locks, retries and services.
type Cache struct {
	mu    sync.Mutex
	items map[string]int
	max   int
}

func (c *Cache) Put(k string, v int) bool {
	c.mu.Lock()
	defer c.mu.Unlock()
	if len(c.items) >= c.max {
		return false
	}
	c.items[k] = v
	return true
}

type Repo interface {
	Load(ctx context.Context, id int) (*User, error)
	Save(ctx context.Context, u *User) error
}
type Service struct{ repo Repo }

func (s *Service) Promote(ctx context.Context, id int) error {
	u, err := s.repo.Load(ctx, id)
	if err != nil {
		return fmt.Errorf("load: %w", err)
	}
	if u.Role == Admin {
		return nil
	}
	u.Role = Admin
	return s.repo.Save(ctx, u)
}
func Retry(n int, f func() error) error {
	var err error
	for i := 0; i < n; i++ {
		if err = f(); err == nil {
			return nil
		}
	}
	return err
}

type Node struct {
	Val  int
	Next *Node
}

func (n *Node) Len() int {
	c := 0
	for ; n != nil; n = n.Next {
		c++
	}
	return c
}

type Ring struct {
	buf        []int
	head, size int
}

func NewRing(n int) *Ring { return &Ring{buf: make([]int, n)} }
func (r *Ring) Push(v int) bool {
	if r.size == len(r.buf) {
		return false
	}
	r.buf[(r.head+r.size)%len(r.buf)] = v
	r.size++
	return true
}
func (r *Ring) Pop() (int, bool) {
	if r.size == 0 {
		return 0, false
	}
	v := r.buf[r.head]
	r.head = (r.head + 1) % len(r.buf)
	r.size--
	return v, true
}
