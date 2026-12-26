package core_test

import (
	"errors"
	"fmt"
	"math/rand/v2"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/core/testdata/handed"
)

// A keeper is a store that always returns the same user, and changes it on each
// call. Only a pointer that the code no longer uses shows that.
type keeper struct {
	numbers []int
	next    int
	user    handed.User
	saved   []*handed.User
}

func (s *keeper) take() int {
	n := s.numbers[s.next%len(s.numbers)]
	s.next++
	return n
}

// odd decides whether a call of Save fails. It depends on the last call of Load,
// because the model leaves out an answer that nothing reads.
func (s *keeper) odd() int { return s.numbers[max(s.next-1, 0)%len(s.numbers)] % 2 }

func (s *keeper) Load(int) (*handed.User, error) {
	n := s.take()
	if n%5 == 0 {
		return nil, nil
	}
	s.user = handed.User{ID: n, Role: role(n)}
	if n%7 == 0 {
		return &s.user, errors.New("failed")
	}
	return &s.user, nil
}

func (s *keeper) Save(u *handed.User) error {
	s.saved = append(s.saved, u)
	for _, u := range s.saved {
		u.ID, u.Role, u.Name = -99, "lost", "lost"
	}
	if s.odd() == 0 {
		return errors.New("failed")
	}
	return nil
}

func (s *keeper) Touch(int) {}

func role(n int) handed.Role {
	if n%3 == 0 {
		return "admin"
	}
	return "viewer"
}

func text(s string) core.Value {
	v := core.Value{Slice: []uint64{}}
	for _, b := range []byte(s) {
		v.Slice = append(v.Slice, uint64(b))
	}
	return v
}

func (s *keeper) answers(calls map[string]int) func(core.Answer) core.Value {
	return func(a core.Answer) core.Value {
		if strings.HasPrefix(a.Call, "Store.Save") {
			return core.Value{Word: bitWord(s.odd() == 0)}
		}
		key := fmt.Sprint(a.Key)
		if _, ok := calls[key]; !ok {
			calls[key] = s.take()
		}
		n := calls[key]
		switch a.Part { // The pointer, its fields that have a model, and the error.
		case 0:
			return core.Value{Word: bitWord(n%5 != 0)}
		case 1:
			return core.Value{Word: uint64(n)}
		case 2:
			return text("")
		case 3:
			return text(string(role(n)))
		}
		return core.Value{Word: bitWord(n%7 == 0 && n%5 != 0)}
	}
}

// The evaluator and Go agree although the store changes everything that it gets.
func TestHandedOver(t *testing.T) {
	word := func(n int) core.Value { return core.Value{Word: uint64(n)} }
	flag := func(b bool) core.Value { return core.Value{Word: bitWord(b)} }
	for name, run := range map[string]func(s *handed.Service, n int) []core.Value{
		"Service.Promote": func(s *handed.Service, n int) []core.Value {
			r, ok, id := s.Promote(n)
			return []core.Value{text(string(r)), flag(ok), word(id)}
		},
		"Service.Again": func(s *handed.Service, n int) []core.Value { a, b := s.Again(n); return []core.Value{word(a), word(b)} },
		"Service.Create": func(s *handed.Service, n int) []core.Value {
			id, ok := s.Create(n)
			return []core.Value{word(id), flag(ok)}
		},
		"Service.Each":    func(s *handed.Service, n int) []core.Value { return []core.Value{word(s.Each(n))} },
		"Service.NoCheck": func(s *handed.Service, n int) []core.Value { return []core.Value{word(s.NoCheck(n))} },
	} {
		t.Run(name, func(t *testing.T) {
			p := evalLoad(t, ".", "./testdata/handed", name)
			assumed := core.ModelAssumptions([]*core.Program{p})
			if assumed[core.HandoversAssumptionKey] == "" || assumed[core.UnknownCallsKey] == "" {
				t.Errorf("assumptions: %v", assumed)
			}
			r := rand.New(rand.NewPCG(1, 2))
			for range 300 {
				numbers := make([]int, 40)
				for i := range numbers {
					numbers[i] = 1 + r.IntN(50)
				}
				n := r.IntN(9) - 3
				native := &keeper{numbers: numbers}
				var want []core.Value
				_, panics := func() (_ int, panics bool) {
					defer func() { panics = recover() != nil }()
					want = run(&handed.Service{Store: native}, n)
					return 0, false
				}()
				arg := core.Value{Fields: []core.Value{{Word: 1}, {Fields: []core.Value{{Word: 1}, text("")}}}}
				got, err := core.EvalAnswers(p, []core.Value{arg, word(n)}, 1<<10, (&keeper{numbers: numbers}).answers(map[string]int{}))
				if panics != errors.Is(err, core.ErrPanic) || !panics && (err != nil || !sameValues(got, want)) {
					t.Fatalf("(%d) with %v: got %v, %v, want %v, panics %v", n, numbers, got, err, want, panics)
				}
			}
		})
	}
}

// In these functions, a store that keeps a pointer could change the result.
func TestHandoverRefusals(t *testing.T) {
	const written, handedOver = "may have changed through another pointer", "code from outside may have changed"
	for name, want := range map[string]string{
		"Two": written, "ByCall": written, "Argument": written, "Part": written, "Chosen": "second name for a struct from outside", "Owner": written,
		"SavedThenRead": handedOver, "SavedInLoop": handedOver, "SavedByCall": handedOver, "Listed": handedOver, "Returned": handedOver, "Copied": handedOver,
		"Deferred": "unsupported use of the address of a local variable",
	} {
		if _, err := core.Load(".", "./testdata/handed", "Service."+name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
	// Go really gives another result.
	numbers := []int{1}
	s := &handed.Service{Store: &keeper{numbers: numbers}}
	if s.Two() != 2 || s.SavedThenRead() != -99 || s.ByCall() != 2 || s.SavedByCall() != -99 {
		t.Error("the store cannot change what the code reads")
	}
}
