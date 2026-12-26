// Package handed changes structs from a store and hands them back.
package handed

type Role string

type User struct {
	ID    int
	Name  string
	Role  Role
	Tags  []string
	Attrs map[string]string
}

type Store interface {
	Load(id int) (*User, error)
	Save(u *User) error
	Touch(id int)
}

type Service struct {
	Store Store
	last  string
}

// Promote returns what it saw before it handed the user back.
func (s *Service) Promote(id int) (Role, bool, int) {
	u, err := s.Store.Load(id)
	if err != nil {
		return "", false, 0
	}
	if u == nil {
		return "none", true, 0
	}
	if u.Role == "admin" {
		return u.Role, true, u.ID
	}
	u.Role = "admin"
	u.ID++
	role, n := u.Role, u.ID
	return role, s.Store.Save(u) == nil, n
}

// Again reads a second answer after a write to the first.
func (s *Service) Again(id int) (int, int) {
	u, _ := s.Store.Load(id)
	if u == nil {
		return -1, -1
	}
	u.ID = id
	first := u.ID
	s.Store.Save(u)
	v, _ := s.Store.Load(id)
	if v == nil {
		return first, -1
	}
	return first, v.ID
}

// Create hands over a struct that it made.
func (s *Service) Create(id int) (int, bool) {
	u := &User{ID: id, Name: "new"}
	if id < 0 {
		u.ID = -id
	}
	n := u.ID
	return n, s.Store.Save(u) == nil
}

// Each changes another struct on each pass.
func (s *Service) Each(n int) int {
	sum := 0
	for i := 0; i < n; i++ {
		u, _ := s.Store.Load(i)
		if u == nil {
			continue
		}
		u.ID += i
		sum += u.ID
		s.Store.Save(u)
	}
	return sum
}

// NoCheck panics if the store returns no user.
func (s *Service) NoCheck(id int) int {
	u, _ := s.Store.Load(id)
	u.ID = id
	return u.ID
}

// In the functions below, a store that returns the same pointer again, or
// changes what it got, shows under another name.

func (s *Service) Two() int {
	a, _ := s.Store.Load(1)
	b, _ := s.Store.Load(2)
	if a == nil || b == nil {
		return 0
	}
	a.ID = 1
	b.ID = 2
	return a.ID
}

func (s *Service) SavedThenRead() int {
	u := &User{ID: 1}
	s.Store.Save(u)
	return u.ID
}

func (s *Service) SavedInLoop(n int) int {
	u, _ := s.Store.Load(1)
	if u == nil {
		return 0
	}
	sum := 0
	for i := 0; i < n; i++ {
		sum += u.ID
		s.Store.Save(u)
	}
	return sum
}

func (s *Service) get(id int) *User {
	u, _ := s.Store.Load(id)
	if u != nil {
		u.ID = id
	}
	return u
}

func (s *Service) ByCall() int {
	a := s.get(1)
	b := s.get(2)
	if a == nil || b == nil {
		return 0
	}
	return a.ID
}

func (s *Service) save(u *User) { s.Store.Save(u) }

func (s *Service) SavedByCall() int {
	u := &User{ID: 1}
	s.save(u)
	return u.ID
}

func (s *Service) Argument(u *User) int {
	v, _ := s.Store.Load(1)
	if u == nil || v == nil {
		return 0
	}
	v.ID = 7
	return u.ID
}

func (s *Service) Part(id *int) int {
	v, _ := s.Store.Load(1)
	if id == nil || v == nil {
		return 0
	}
	v.ID = 7
	return *id
}

type Shop struct{ Owner User }

func (s *Service) Owner(o *Shop) int {
	v, _ := s.Store.Load(1)
	if o == nil || v == nil {
		return 0
	}
	v.ID = 7
	return o.Owner.ID
}

func (s *Service) Listed(tags []string) string {
	u := &User{Tags: tags}
	s.Store.Save(u)
	if len(tags) == 0 {
		return ""
	}
	return tags[0]
}

func (s *Service) Chosen(b bool) int {
	u, _ := s.Store.Load(1)
	v, _ := s.Store.Load(2)
	if u == nil || v == nil {
		return 0
	}
	w := u
	if b {
		w = v
	}
	u.ID = 5
	return w.ID
}

func (s *Service) Deferred() int {
	u := &User{ID: 1}
	defer s.Store.Save(u)
	return u.ID
}

func (s *Service) Returned() *User {
	u := &User{ID: 1}
	s.Store.Save(u)
	return u
}

func (s *Service) Copied() string {
	u := &User{ID: 1, Tags: []string{"a"}}
	old := *u
	s.Store.Save(u)
	return old.Tags[0]
}
