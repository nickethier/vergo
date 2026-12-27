package core_test

import (
	"encoding/json"
	"errors"
	"fmt"
	"math/rand/v2"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/core/testdata/unknown"
)

func loadUnknown(t *testing.T, name string) *core.Program {
	t.Helper()
	return evalLoad(t, ".", "./testdata/unknown", name)
}

// A script is code from outside that returns the numbers in a list.
type script struct {
	unknown.Store
	numbers []int
	next    int
}

func (s *script) Log(string) {}

func (s *script) take() (int, error) {
	n := s.numbers[s.next%len(s.numbers)]
	s.next++
	if n%3 == 0 {
		return n, errors.New("failed")
	}
	return n, nil
}

func (s *script) Get(int) (int, error) { return s.take() }

func (s *script) Item(int) unknown.Item {
	n, _ := s.take()
	return unknown.Item{Name: strings.Repeat("x", n&7), N: int32(n)}
}

// answers gives the evaluator what the script returns. The parts of one answer
// come from one call, which a key stands for.
func (s *script) answers(calls map[string]int) func(core.Answer) core.Value {
	return func(a core.Answer) core.Value {
		key := fmt.Sprint(a.Key)
		if _, ok := calls[key]; !ok {
			calls[key], _ = s.take()
		}
		n := calls[key]
		switch {
		case a.Type == "string":
			return core.Value{Slice: make([]uint64, n&7)}
		case a.Type == "int32":
			return core.Value{Word: uint64(int64(int32(n)))}
		case strings.HasPrefix(a.Call, "Store.Get") && a.Part == 1:
			return core.Value{Word: bitWord(n%3 == 0)}
		}
		return core.Value{Word: uint64(n)}
	}
}

// The evaluator and Go agree on what a function does with the answers. Each call
// has a key of its own, also in a loop and in a function that runs twice.
func TestUnknownAnswers(t *testing.T) {
	number := func(n int, err error) []uint64 { return []uint64{uint64(n), bitWord(err != nil)} }
	for name, run := range map[string]func(s *script, id, times int) []uint64{
		"Fetch":    func(s *script, id, _ int) []uint64 { return number(unknown.Fetch(s, id)) },
		"Twice":    func(s *script, id, _ int) []uint64 { return []uint64{uint64(unknown.Twice(s, id))} },
		"Retry":    func(s *script, id, times int) []uint64 { return number(unknown.Retry(s, id, times)) },
		"Sum":      func(s *script, _, times int) []uint64 { return []uint64{uint64(unknown.Sum(s, times))} },
		"ItemSize": func(s *script, id, _ int) []uint64 { return []uint64{uint64(unknown.ItemSize(s, id))} },
	} {
		p := loadUnknown(t, name)
		r := rand.New(rand.NewPCG(1, 2))
		for range 200 {
			numbers := make([]int, 40)
			for i := range numbers {
				numbers[i] = r.IntN(100) - 50
			}
			id, times := r.IntN(9), r.IntN(5)
			args := []core.Value{{Word: 1}}
			switch name {
			case "Sum":
				args = append(args, core.Value{Word: uint64(times)})
			case "Retry":
				args = append(args, core.Value{Word: uint64(id)}, core.Value{Word: uint64(times)})
			default:
				args = append(args, core.Value{Word: uint64(id)})
			}
			native, model := &script{numbers: numbers}, &script{numbers: numbers}
			want := run(native, id, times)
			calls := map[string]int{}
			got, err := core.EvalAnswers(p, args, 1<<10, model.answers(calls))
			if err != nil {
				t.Fatalf("%s: %v", name, err)
			}
			for i, w := range want {
				if got[i].Word != w {
					t.Fatalf("%s(%d, %d) with %v: %v, want %v", name, id, times, numbers, got, want)
				}
			}
			if len(calls) != native.next {
				t.Fatalf("%s: %d keys for %d calls", name, len(calls), native.next)
			}
		}
	}
}

// A list from outside can have any length and any elements that Go can hold.
func TestUnknownLists(t *testing.T) {
	p := loadUnknown(t, "Largest")
	item := func(n uint64) core.Value { return core.Value{Fields: []core.Value{{}, {Word: n}}} }
	run := func(list core.Value) ([]core.Value, error) {
		return core.EvalAnswers(p, []core.Value{{Word: 1}}, 100, func(core.Answer) core.Value { return list })
	}
	for want, list := range []core.Value{{}, {Fields: []core.Value{item(1)}}, {Fields: []core.Value{item(^uint64(0)), item(2), item(1)}}} {
		if got, err := run(list); err != nil || got[0].Word != uint64(want) {
			t.Errorf("%v: %v %v, want %d", list, got, err, want)
		}
	}
	if got, err := run(core.Value{Fields: []core.Value{{Word: 3}}}); err == nil {
		t.Errorf("a list of numbers is a list of items: %v", got)
	}
	text, err := core.Render(p, "auto")
	if want := "Vergo.answerList 9223372036854775807 (fun x"; err != nil || !strings.Contains(text, want) {
		t.Errorf("%v, want %s in\n%s", err, want, text)
	}
}

func TestUnknownReceiver(t *testing.T) {
	p := loadUnknown(t, "Meter.Both")
	replies := []int{5, 12}
	m := unknown.Meter{Last: 1, Read: func(int) int { n := replies[0]; replies = replies[1:]; return n }}
	want := m.Both()
	calls := map[string]int{}
	got, err := core.EvalAnswers(p, []core.Value{{Fields: []core.Value{{Word: 1}, {Word: 1}}}}, 100, func(a core.Answer) core.Value {
		key := fmt.Sprint(a.Key)
		if _, ok := calls[key]; !ok {
			calls[key] = []int{5, 12}[len(calls)]
		}
		return core.Value{Word: uint64(calls[key])}
	})
	if err != nil || got[0].Word != uint64(want) || got[1].Fields[1].Word != uint64(m.Last) {
		t.Fatalf("%v %v, want %d and %d", got, err, want, m.Last)
	}
	// Without answers, the evaluator cannot run it.
	if _, err := core.EvalFuel(p, []core.Value{{Fields: []core.Value{{Word: 1}, {Word: 1}}}}, 100); !errors.Is(err, core.ErrUnknownCall) {
		t.Errorf("no answers: %v", err)
	}
	// A nil function panics.
	if _, err := core.EvalAnswers(p, []core.Value{{Fields: []core.Value{{Word: 0}, {Word: 1}}}}, 100, nil); !errors.Is(err, core.ErrPanic) {
		t.Errorf("nil function: %v", err)
	}
	if _, err := core.EvalAnswers(loadUnknown(t, "Empty"), nil, 100, nil); !errors.Is(err, core.ErrPanic) {
		t.Errorf("nil function that the code forgot: %v", err)
	}
}

func TestUnknownModels(t *testing.T) {
	for name, calls := range map[string]string{
		"Fetch": "Store.Get, Store.Log", "Twice": "Store.Get, Store.Log", "Sum": "Store.Get, Store.Log", "ItemSize": "Store.Item",
		"Named": "Store.Find", "FindTwice": "Store.Find", "Meter.Next": "Meter.Read", "Meter.Both": "Meter.Read", "Apply": "Apply.f",
		"Empty": "Meter.Read", "Expired": "time.Now", "Age": "time.Now", "Left": "time.Now",
		"Missing": "Store.Get", "UseNum": "Store.Use", "Fill": "Store.Fill",
		"Raw": "Store.Raw", "Self": "Store.Get, Store.Self", "Largest": "Store.All", "Both": "Counter.Count",
		"Plain": "", "HasStore": "",
	} {
		p, err := core.Load(".", "./testdata/unknown", name)
		if err != nil {
			t.Errorf("%s: %v", name, err)
			continue
		}
		if got := strings.Join(p.UnknownCalls(), ", "); got != calls {
			t.Errorf("%s calls %s", name, got)
		}
		text := core.ModelAssumptions([]*core.Program{p})[core.UnknownCallsKey]
		if (text != "") != (calls != "") || !strings.Contains(text, calls) {
			t.Errorf("%s assumes %q", name, text)
		}
		if err := core.OnlyForRules([]*core.Program{p}); (err != nil) != (calls != "") {
			t.Errorf("%s in a contract: %v", name, err)
		}
		r, err := core.Render(p, "auto")
		if err != nil {
			t.Errorf("%s: %v", name, err)
		} else if calls == "" && strings.Contains(r, "answer") {
			t.Errorf("%s has answers", name)
		}
	}
}

// Whoever reads the report of a function that looks into an error from unknown
// code learns that this error has to behave.
func TestUnknownErrorsAreTrusted(t *testing.T) {
	for name, want := range map[string]bool{"Missing": true, "Fetch": false} {
		if got := core.ModelAssumptions([]*core.Program{loadUnknown(t, name)})[core.TrustedErrorsKey] != ""; got != want {
			t.Errorf("%s trusts errors: %v", name, got)
		}
	}
}

func TestUnknownRefusals(t *testing.T) {
	for name, want := range map[string]string{
		"Rows":   "result of type [][]int from code from outside",
		"Table":  "gets a map from code from outside",
		"Any":    "gets an interface without methods from code from outside",
		"Change": "store to read-only slice",
		"Extend": "append to a slice that something else may reach",
		"Send":   "hands a slice to code from outside",
		"Map":    "hands a map to code from outside",
		"Each":   "hands a function to code from outside",
		"UseBox": "hands an interface with a pointer or slice in it to code from outside", "ReportFailure": "hands an interface with a pointer or slice in it to code from outside",
		"Write": "", "Go": "", "Defer": "",
	} {
		if _, err := core.Load(".", "./testdata/unknown", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: %v", name, err)
		}
	}
}

// Validate rejects a program in which two calls could get the same answer, or
// that hides a call.
func TestUnknownValidation(t *testing.T) {
	change := func(name string, edit func(p *core.Program)) error {
		data, err := json.Marshal(loadUnknown(t, name))
		if err != nil {
			t.Fatal(err)
		}
		p := new(core.Program)
		if err := json.Unmarshal(data, p); err != nil {
			t.Fatal(err)
		}
		if err := core.Validate(p); err != nil {
			t.Fatalf("%s: %v", name, err)
		}
		edit(p)
		return core.Validate(p)
	}
	each := func(p *core.Program, visit func(e *core.Expr)) {
		var expr func(e *core.Expr)
		expr = func(e *core.Expr) {
			if e != nil {
				visit(e)
				for _, a := range e.Args {
					expr(a)
				}
			}
		}
		var node func(n *core.Node)
		node = func(n *core.Node) {
			if n == nil {
				return
			}
			for _, e := range append(append(append([]*core.Expr{}, n.Checks...), n.Values...), n.Cond) {
				expr(e)
			}
			node(n.Yes)
			node(n.No)
		}
		node(p.Entry)
		node(p.Step)
	}
	keys := func(id int) func(p *core.Program) {
		return func(p *core.Program) {
			each(p, func(e *core.Expr) {
				if e.Op == "world" {
					e.ID = id
				}
			})
		}
	}
	for i, c := range []struct {
		name string
		edit func(p *core.Program)
	}{
		{"Twice", keys(1)},
		{"FindTwice", keys(0)},
		{"Sum", keys(2)}, // also the key of the next pass
		{"Retry", keys(0)},
		{"Fetch", func(p *core.Program) { p.Unknown = nil }},
		{"Fetch", func(p *core.Program) { p.World = 0 }},
		{"Fetch", func(p *core.Program) { p.World = 2 }},
		{"Twice", func(p *core.Program) { p.Callees[0].World = 1 }},
		{"Fetch", func(p *core.Program) {
			each(p, func(e *core.Expr) {
				if e.Op == "answer" {
					e.Args = []*core.Expr{{Op: "const", Type: "string"}}
				}
			})
		}},
		{"Raw", func(p *core.Program) { // A list of lists has no answer.
			each(p, func(e *core.Expr) {
				if e.Op == "answer" {
					e.Type = "slice:[]uint8"
				}
			})
		}},
		{"Expired", func(p *core.Program) { // Only an int64 or uint64 is a field of a time.
			each(p, func(e *core.Expr) {
				if e.Op == "answer-time" {
					e.Type = "int32"
				}
			})
		}},
		{"Retry", func(p *core.Program) { // Each pass asks with the first key.
			each(p, func(e *core.Expr) {
				if e.Op == "world" {
					e.Args = []*core.Expr{{Op: "const", Type: "string"}}
				}
			})
		}},
	} {
		if err := change(c.name, c.edit); err == nil {
			t.Errorf("change %d of %s is valid", i, c.name)
		}
	}
}
