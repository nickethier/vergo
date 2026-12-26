// Package maps has functions that look up keys in a map from their caller.
package maps

import "errors"

type Config struct {
	Dev  bool
	Port string
}

// FromEnv reads a few fixed keys and keeps the defaults for the others.
func FromEnv(env map[string]string) Config {
	c := Config{Dev: env["DEV"] == "1", Port: "8080"}
	if port, ok := env["PORT"]; ok {
		c.Port = port
	}
	return c
}

// Get tells a missing key from one with a zero value.
func Get(m map[string]int, key string, fallback int) int {
	if v, ok := m[key]; ok {
		return v
	}
	return fallback
}

type Plan struct {
	Seats int
	Trial bool
}

var ErrUnknown = errors.New("unknown plan")

func Seats(plans map[string]Plan, name string) (int, error) {
	p, ok := plans[name]
	if !ok {
		return 0, ErrUnknown
	}
	return p.Seats, nil
}

type Set map[string]struct{}

func (s Set) Has(name string) bool {
	_, ok := s[name]
	return ok
}

type Role uint8

// Can converts the computed key to a byte before the lookup.
func Can(levels map[Role]int32, role Role, by int) bool {
	return levels[role+Role(by)] > 0
}

func Flag(m map[bool]string, on bool) string { return m[on] }

// Size counts keys, not entries of the model.
func Size(m map[int8]bool) (int, bool) { return len(m), len(m) == 0 }

// Either looks in two maps, which may be the same one.
func Either(first, second map[string]int, key string) int {
	if v, ok := first[key]; ok {
		return v
	}
	return second[key]
}

// Pick chooses a map and then looks in it.
func Pick(a, b map[string]int, first bool, key string) int {
	m := a
	if first {
		m = b
	}
	return m[key]
}

// All looks up a key on each visit.
func All(granted map[string]bool, names []string) bool {
	for _, name := range names {
		if !granted[name] {
			return false
		}
	}
	return true
}

// Known calls a method of the map on each visit.
func (s Set) Known(names []string) []string {
	var known []string
	for _, name := range names {
		if s.Has(name) {
			known = append(known, name)
		}
	}
	return known
}

// Largest gets two results from each call.
func Largest(plans map[string]Plan, names []string) int {
	most := 0
	for _, name := range names {
		if n, err := Seats(plans, name); err == nil && n > most {
			most = n
		}
	}
	return most
}

// Resolve follows at most three aliases.
func Resolve(aliases map[string]string, name string) string {
	for i := 0; i < 3; i++ {
		next, ok := aliases[name]
		if !ok {
			return name
		}
		name = next
	}
	return name
}

// Defaults passes a new map. The later write to a key counts.
func Defaults(key, value string) Config {
	env := map[string]string{"DEV": "1", "PORT": "80"}
	env[key] = value
	return FromEnv(env)
}

func None() Config { return FromEnv(nil) }

// Team passes a new map of structs.
func Team(name string, seats int) (int, error) {
	return Seats(map[string]Plan{"free": {Seats: 1}, "team": {Seats: seats, Trial: true}}, name)
}

type Param struct{ Key, Value string }

type Params []Param

// ByName is the same lookup in a slice. Its receiver is a named slice.
func (p Params) ByName(key string) string {
	for _, param := range p {
		if param.Key == key {
			return param.Value
		}
	}
	return ""
}

// Milestone 99 added maps as results and slices as elements.

func Same(m map[string]int) map[string]int { return m }

func Make(key string) map[string]int { return map[string]int{key: 1} }

func Lists(m map[string][]int, key string) int { return len(m[key]) }
