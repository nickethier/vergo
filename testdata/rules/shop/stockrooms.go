package shop

import (
	"errors"
	"fmt"
	"log/slog"
	"sort"
	"strings"
	"sync"
)

var (
	errNoDepot  = errors.New("unknown depot")
	errShort    = errors.New("not enough stock")
	errQuantity = errors.New("quantity must be positive")
)

// Movement is one change of the stock.
type Movement struct {
	Depot  string
	Item   string
	Count  int
	Reason string
}

// Stockrooms keeps the stock of several depots and a log of each item.
type Stockrooms struct {
	mu       sync.Mutex
	name     string
	stock    map[string]map[string]int
	history  map[string][]Movement
	reserved map[string]int
	closed   map[string]struct{}
	limit    int
	moves    int
}

func NewStockrooms(name string, limit int, places ...string) *Stockrooms {
	w := &Stockrooms{
		name:     name,
		stock:    map[string]map[string]int{},
		history:  map[string][]Movement{},
		reserved: map[string]int{},
		closed:   map[string]struct{}{},
		limit:    limit,
	}
	for _, p := range places {
		w.stock[p] = map[string]int{}
	}
	return w
}

func (w *Stockrooms) record(m Movement) {
	w.history[m.Item] = append(w.history[m.Item], m)
	w.moves++
}

func (w *Stockrooms) open(place string) error {
	if _, closed := w.closed[place]; closed {
		return fmt.Errorf("depot %s is closed", place)
	}
	if _, ok := w.stock[place]; !ok {
		return errNoDepot
	}
	return nil
}

// Receive adds goods to a depot.
func (w *Stockrooms) Receive(place, item string, n int) error {
	w.mu.Lock()
	defer w.mu.Unlock()
	if n <= 0 {
		return errQuantity
	}
	if err := w.open(place); err != nil {
		return err
	}
	if w.stock[place][item] > w.limit-n {
		return fmt.Errorf("no room for %d of %s", n, item)
	}
	w.stock[place][item] += n
	w.record(Movement{Depot: place, Item: item, Count: n, Reason: "received"})
	slog.Info("received goods", "depot", place, "item", item, "count", n)
	return nil
}

// Transfer moves goods from one depot to another. It changes nothing if it
// fails.
func (w *Stockrooms) Transfer(from, to, item string, n int) error {
	w.mu.Lock()
	defer w.mu.Unlock()
	if n <= 0 {
		return errQuantity
	}
	for _, place := range []string{from, to} {
		if err := w.open(place); err != nil {
			return err
		}
	}
	have := w.stock[from][item]
	if have-w.reserved[item] < n {
		return errShort
	}
	if have == n {
		delete(w.stock[from], item)
	} else {
		w.stock[from][item] = have - n
	}
	w.stock[to][item] += n
	w.record(Movement{Depot: from, Item: item, Count: -n, Reason: "transfer"})
	w.record(Movement{Depot: to, Item: item, Count: n, Reason: "transfer"})
	return nil
}

func (w *Stockrooms) Count(place, item string) int {
	w.mu.Lock()
	defer w.mu.Unlock()
	return w.stock[place][item]
}

func (w *Stockrooms) Last(item string) (Movement, bool) {
	w.mu.Lock()
	defer w.mu.Unlock()
	list := w.history[item]
	if len(list) == 0 {
		return Movement{}, false
	}
	return list[len(list)-1], true
}

func (w *Stockrooms) Close(place string) { w.closed[place] = struct{}{} }

// LayeredSettings merges values from several sources, as a configuration library does.
type LayeredSettings struct {
	defaults  map[string]any
	overrides map[string]any
	aliases   map[string]string
	env       map[string][]string
	strict    bool
	reads     int
}

func NewLayeredSettings() *LayeredSettings {
	return &LayeredSettings{defaults: map[string]any{}, overrides: map[string]any{}, aliases: map[string]string{}, env: map[string][]string{}}
}

func (s *LayeredSettings) realKey(key string) string {
	if to, ok := s.aliases[key]; ok {
		return to
	}
	return key
}

func (s *LayeredSettings) SetDefault(key string, v any) { s.defaults[s.realKey(key)] = v }
func (s *LayeredSettings) Set(key string, v any)        { s.overrides[s.realKey(key)] = v }

func (s *LayeredSettings) Alias(alias, key string) error {
	if alias == key {
		return fmt.Errorf("alias %q for itself", alias)
	}
	if v, ok := s.overrides[alias]; ok {
		delete(s.overrides, alias)
		s.overrides[key] = v
	}
	s.aliases[alias] = key
	return nil
}

func (s *LayeredSettings) find(key string) (any, bool) {
	s.reads++
	key = s.realKey(key)
	if v, ok := s.overrides[key]; ok {
		return v, true
	}
	v, ok := s.defaults[key]
	return v, ok
}

func (s *LayeredSettings) Int(key string) (int, error) {
	v, ok := s.find(key)
	if !ok {
		if s.strict {
			return 0, fmt.Errorf("no setting %q", key)
		}
		return 0, nil
	}
	switch v := v.(type) {
	case int:
		return v, nil
	case bool:
		if v {
			return 1, nil
		}
		return 0, nil
	case string:
		return len(v), nil
	}
	return 0, fmt.Errorf("setting %q has another type", key)
}

func (s *LayeredSettings) IsSet(key string) bool { _, ok := s.find(key); return ok }

// RoleBook says who can do what. RoleBook have grants, and users have roles.
type RoleBook struct {
	grants  map[string]map[string]bool
	roles   map[string][]string
	blocked map[string]bool
	owner   string
	max     int
	version int
}

func NewRoleBook(owner string) *RoleBook {
	return &RoleBook{grants: map[string]map[string]bool{}, roles: map[string][]string{}, blocked: map[string]bool{}, owner: owner, max: 10}
}

func (a *RoleBook) Grant(role, action string) {
	set, ok := a.grants[role]
	if !ok {
		set = map[string]bool{}
		a.grants[role] = set
	}
	set[action] = true
	a.version++
}

func (a *RoleBook) Revoke(role, action string) {
	if set, ok := a.grants[role]; ok {
		delete(set, action)
		a.version++
	}
}

func (a *RoleBook) Assign(user, role string) error {
	if len(a.roles[user]) >= a.max {
		return errors.New("too many roles")
	}
	for _, r := range a.roles[user] {
		if r == role {
			return nil
		}
	}
	a.roles[user] = append(a.roles[user], role)
	return nil
}

func (a *RoleBook) Can(user, action string) bool {
	if a.blocked[user] {
		return false
	}
	if user == a.owner {
		return true
	}
	for _, r := range a.roles[user] {
		if a.grants[r][action] {
			return true
		}
	}
	return false
}

func (a *RoleBook) Users() []string {
	var out []string
	for u := range a.roles {
		out = append(out, u)
	}
	sort.Strings(out)
	return out
}

// Section returns the part of a key in front of the delimiter.
func Section(key, delim string) string {
	return strings.Split(key, delim)[0]
}

// Audit writes to a logger that a rule can leave out.
type Audit struct {
	log    *slog.Logger
	events map[string][]string
	strict bool
}

func NewAudit(log *slog.Logger) *Audit { return &Audit{log: log, events: map[string][]string{}} }

func (a *Audit) Note(who, what string) {
	if a.log != nil {
		a.log.Info("event", "who", who, "what", what)
	}
	a.events[who] = append(a.events[who], what)
}

func (a *Audit) Must(who, what string) {
	a.log.Warn("must", "who", who)
	a.Note(who, what)
}
