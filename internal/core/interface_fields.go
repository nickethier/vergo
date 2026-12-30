package core

import (
	"go/types"
	"slices"
	"strings"
)

// A struct often holds an interface and gets its methods from there:
//
//	type Schedule interface{ next(last time.Time) time.Time }
//
//	type Job struct {
//		Schedule
//		name string
//	}
//
// The method next is unexported, so Vergo lists all types that a Schedule can
// hold, see sealed.go. A Job is one of them, because it has the method too. So a
// Job could hold a Job, which has no finite model, and the field was left out.
//
// Code rarely does that. This model keeps Job in the list of types, so that no
// value of the interface is forgotten, but gives it no field for the contents.
// Vergo then rejects code that calls a method of a Job inside a Schedule, unless
// the path knows that it holds another type.

// apartFromHolders returns s without the contents of the types that lead back to
// the interface that holds them. It returns nil if there are none, or if err, the
// reason why s was not enough, is not about a field with such an interface.
func (s *variantSet) apartFromHolders(err error) *variantSet {
	if s.apart != nil || !strings.Contains(err.Error(), " is not modeled") {
		return nil
	}
	stopped := false
	out := *s
	for key, held := range s.types {
		if key == errorRecord || key == anyInterface {
			continue
		}
		name, _, _ := strings.Cut(strings.TrimPrefix(key, "record:"), "#")
		stops := strings.Contains(err.Error(), " of type "+name+" is not modeled")
		for _, t := range held {
			if s.leadsTo(t, key, map[types.Type]bool{}) {
				if out.apart == nil {
					out.apart = map[string][]types.Type{}
				}
				out.apart[key] = append(out.apart[key], t)
				stopped = stopped || stops
			}
		}
	}
	if !stopped {
		return nil
	}
	return &out
}

// isApart reports whether held has no field in the record of interface key.
func (s *variantSet) isApart(key string, held types.Type) bool {
	return s != nil && slices.ContainsFunc(s.apart[key], func(t types.Type) bool { return types.Identical(t, held) })
}

// leadsTo reports whether a value of type t can hold or point to a value of the
// interface key.
func (s *variantSet) leadsTo(t types.Type, key string, seen map[types.Type]bool) bool {
	t = types.Unalias(t)
	if seen[t] {
		return false
	}
	seen[t] = true
	if types.IsInterface(t) {
		inner, ok := s.record(t)
		return ok && (inner == key || slices.ContainsFunc(s.types[inner], func(held types.Type) bool { return s.leadsTo(held, key, seen) }))
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		for f := range u.Fields() {
			if s.leadsTo(f.Type(), key, seen) {
				return true
			}
		}
	case *types.Pointer:
		return s.leadsTo(u.Elem(), key, seen)
	case *types.Slice:
		return s.leadsTo(u.Elem(), key, seen)
	case *types.Array:
		return s.leadsTo(u.Elem(), key, seen)
	case *types.Map:
		return s.leadsTo(u.Elem(), key, seen)
	}
	return false
}
