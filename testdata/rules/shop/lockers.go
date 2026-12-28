package shop

import (
	"errors"
	"sync"
)

// Lockers of the pickup point: a registry that keeps several maps in step.

var (
	ErrLockerTaken = errors.New("locker taken")
	ErrHallFull    = errors.New("hall full")
)

type locker struct {
	member, hall string
	level        int
	open         bool
}

type hallCount struct{ open, total int }

type LockerLimits struct{ PerMember, OpenPerHall, PerHall int }

type Lockers struct {
	mu       sync.Mutex
	limits   LockerLimits
	byID     map[string]locker
	halls    map[string]hallCount
	byMember map[string]int
}

func NewLockers(limits LockerLimits) *Lockers {
	return &Lockers{limits: limits, byID: make(map[string]locker), halls: make(map[string]hallCount), byMember: make(map[string]int)}
}

func (l *Lockers) store(id string, k locker) {
	l.byID[id] = k
	h := l.halls[k.hall]
	h.total++
	if k.open {
		h.open++
		l.byMember[k.member]++
	}
	l.halls[k.hall] = h
}

func (l *Lockers) drop(id string) {
	k := l.byID[id]
	delete(l.byID, id)
	h := l.halls[k.hall]
	h.total--
	if k.open {
		h.open--
		l.byMember[k.member]--
	}
	l.halls[k.hall] = h
}

// Assign gives a locker to a member. To do it again changes nothing.
func (l *Lockers) Assign(id, member, hall string) error {
	l.mu.Lock()
	defer l.mu.Unlock()
	if k, ok := l.byID[id]; ok {
		if k.member != member {
			return ErrLockerTaken
		}
		return nil
	}
	h := l.halls[hall]
	switch {
	case l.limits.PerMember > 0 && l.byMember[member] >= l.limits.PerMember,
		l.limits.OpenPerHall > 0 && h.open >= l.limits.OpenPerHall,
		l.limits.PerHall > 0 && h.total >= l.limits.PerHall:
		return ErrHallFull
	}
	l.store(id, locker{member: member, hall: hall, level: h.total, open: true})
	return nil
}

// Close ends the use of a locker, which its member keeps.
func (l *Lockers) Close(id string) {
	l.mu.Lock()
	defer l.mu.Unlock()
	if k, ok := l.byID[id]; ok && k.open {
		l.drop(id)
		k.open = false
		l.store(id, k)
	}
}

func (l *Lockers) Hall(id string) string {
	l.mu.Lock()
	defer l.mu.Unlock()
	return l.byID[id].hall
}

func (l *Lockers) Open(hall string) int {
	l.mu.Lock()
	defer l.mu.Unlock()
	return l.halls[hall].open
}
