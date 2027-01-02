package core

import (
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// net/url asks two addressQuestions. A rule that calls url.Parse twice with the
// same text needs the same answers in both calls, or the results can differ. So
// in a rule with more than one call, the answers depend only on the text that the
// question is about, and not on the call. The report names this assumption. It
// says nothing about other code from outside, whose answers stay unrelated.
//
// The key of such an answer starts with 0 and the number of the question. The key
// of any other answer starts with the number of its call, which is never 0. So no
// other call has this key.
//
// A rule with one call keeps the model and the report that it has without this.

const (
	steadyOp = "steady" // the key for question ID about the text in its arguments

	// steadyMark is at the end of the name of a question with such answers.
	steadyMark = "·steady"

	steadyText = "url.Parse gives the same answer for the same text: Go's URL settings (GODEBUG) do not change while the program runs. It runs code that Vergo does not know: %s. The proof lets each of these return any value of its type, but always the same one for the same text. Vergo assumes that they return, which excludes a panic, and that they change nothing that the checked code uses."
)

// steadyQuestions are the functions of addressQuestions, each at its number.
var steadyQuestions = []string{1: "vergoIsIPv4", 2: "vergoOldColons"}

// steadyQuestion returns the number of the question with this name in
// Program.Unknown, or 0.
func steadyQuestion(name string) int {
	question, ok := strings.CutSuffix(name, steadyMark)
	if !ok {
		return 0
	}
	return max(0, slices.IndexFunc(steadyQuestions, func(f string) bool { return f != "" && addressQuestions[f] == question }))
}

// steadyInputs is the number of texts that a question is about.
func steadyInputs(question int) int {
	if question == 1 {
		return 1
	}
	return 0
}

func steadyPrefix(question int) []uint64 { return []uint64{0, uint64(question)} }

// steadyAnswer reports whether e is an answer that depends only on a text.
func steadyAnswer(e *Expr) bool {
	return isAnswer(e) && len(e.Args) == 1 && e.Args[0] != nil && e.Args[0].Op == steadyOp
}

// asksSteady reports whether p itself has such an answer.
func (p *Program) asksSteady() bool { return visitExpressions(p, steadyAnswer) }

// reachesSteady reports whether p or a function that it calls has one.
func (p *Program) reachesSteady() bool {
	return slices.ContainsFunc(p.Unknown, func(name string) bool { return steadyQuestion(name) != 0 }) || slices.ContainsFunc(p.Callees, (*Program).reachesSteady)
}

// parsesAgain reports whether a run of the root can have more than one call of
// net/url that asks a question.
func (g *graph) parsesAgain() bool {
	if g.again == nil {
		count := addressCalls{g.unknown, map[*ssa.Function]int{}}
		again := count.of(g.unknown) > 1
		g.again = &again
	}
	return *g.again
}

// addressCalls counts, for each function, the calls that it can lead to. 2 stands
// for any larger number. A call in a loop, or in a function that is passed on or
// calls itself, counts as 2.
type addressCalls struct {
	root   *ssa.Function
	counts map[*ssa.Function]int
}

func (a addressCalls) of(f *ssa.Function) int {
	if f == nil {
		return 0
	}
	if n, ok := a.counts[f]; ok {
		return n
	}
	origin := f
	if f.Origin() != nil {
		origin = f.Origin()
	}
	for origin.Pkg == nil && origin.Parent() != nil {
		origin = origin.Parent()
	}
	if origin.Pkg != nil && origin.Pkg.Pkg.Path() == addressPackage {
		for c := range unknownCallSites(f) {
			if addressQuestion(c.Call.StaticCallee()) != "" {
				a.counts[f] = 1
				return 1
			}
		}
		a.counts[f] = 0
		return 0
	}
	if origin.Pkg != nil && !ownCode(origin, a.root) {
		a.counts[f] = 0
		return 0
	}
	a.counts[f] = 2 // for a function that calls itself
	if f.Pkg != nil {
		buildBody(f)
	}
	n, self := 0, false
	for _, b := range f.Blocks {
		times := 1
		if inCycle(b) {
			times = 2
		}
		for _, inst := range b.Instrs {
			var called *ssa.Function
			if c, ok := inst.(ssa.CallInstruction); ok {
				called = c.Common().StaticCallee()
			}
			if called == f {
				self = true
			} else {
				n += times * a.of(called)
			}
			for _, x := range inst.Operands(nil) {
				passed, _ := (*x).(*ssa.Function)
				if passed != nil && passed != called && passed != f {
					if c, ok := inst.(*ssa.MakeClosure); ok && onlyCalled(c) {
						continue // StaticCallee finds these calls.
					}
					n += 2 * a.of(passed)
				}
			}
		}
	}
	if self {
		n *= 2
	}
	a.counts[f] = min(n, 2)
	return a.counts[f]
}

// onlyCalled reports whether the code only calls c.
func onlyCalled(c *ssa.MakeClosure) bool {
	for _, r := range *c.Referrers() {
		call, ok := r.(ssa.CallInstruction)
		if !ok || call.Common().Value != c || slices.Contains(call.Common().Args, ssa.Value(c)) {
			return false
		}
	}
	return true
}

// steadyKey makes the key for the question that c asks.
func (l *lowering) steadyKey(env bindings, c *ssa.Call, name string) (*Expr, error) {
	key := &Expr{Op: steadyOp, Type: "string", ID: steadyQuestion(name)}
	for _, a := range c.Call.Args {
		x := l.value(env, a)
		if x == nil || !types.Identical(a.Type().Underlying(), types.Typ[types.String]) {
			return nil, l.fail(c, "unsupported question of net/url")
		}
		key.Args = append(key.Args, x)
	}
	return key, nil
}

// validateSteady checks that such keys belong to the questions that p lists, and
// that p asks these in no other way.
func (b *bodyValidator) validateSteady() error {
	p := b.p
	if p.holed || p.joined {
		return nil // See validateWorld.
	}
	used, err := map[string]bool{}, error(nil)
	keys := map[*Expr]bool{}
	visitExpressions(p, func(e *Expr) bool {
		switch question := steadyQuestion(e.Value); {
		case steadyAnswer(e):
			key := e.Args[0]
			keys[key] = true
			if question == 0 || key.ID != question || len(key.Args) != steadyInputs(question) || !slices.Contains(p.Unknown, e.Value) {
				err = fmt.Errorf("invalid key of a steady answer")
			}
			used[e.Value] = true
		case isAnswer(e) && question != 0:
			err = fmt.Errorf("steady answer with the key of a call")
		}
		return err != nil
	})
	if err != nil {
		return err
	}
	if visitExpressions(p, func(e *Expr) bool { return e.Op == steadyOp && !keys[e] }) {
		return fmt.Errorf("steady key used outside an answer")
	}
	if len(used) != 0 && (p.Writable || p.hasMemory() || p.HasStorage()) {
		return fmt.Errorf("steady answer in an unsupported context")
	}
	return nil
}

// SharedCopies finds functions of net/url that the code calls in several places,
// and whose code is the same there. The model has such a function once, at the first
// place. The result has the namespaces of the other places, each with that of the
// first. Only rules with steady answers share functions, because url.Parse is large
// and published proofs depend on where the other models have their functions. The
// small functions stay where they are, as the libraries of the rule prover look for
// them there.
func SharedCopies(root *Program) map[string]string {
	if !root.reachesSteady() {
		return nil
	}
	sums := map[*Program][sha256.Size]byte{}
	var sum func(p *Program) ([sha256.Size]byte, bool)
	sum = func(p *Program) ([sha256.Size]byte, bool) {
		if s, ok := sums[p]; ok {
			return s, true
		}
		own := *p
		own.Callees = nil
		text, err := json.Marshal(&own)
		if err != nil {
			return [sha256.Size]byte{}, false
		}
		for _, q := range p.Callees {
			s, ok := sum(q)
			if !ok {
				return s, false
			}
			text = append(text, s[:]...)
		}
		sums[p] = sha256.Sum256(text)
		return sums[p], true
	}
	firsts, shared := map[[sha256.Size]byte]string{}, map[string]string{}
	var visit func(p *Program, prefix string)
	visit = func(p *Program, prefix string) {
		for i, q := range p.RenderedCallees() {
			path := prefix + CalleeNamespace(i)
			if q.Package != addressPackage || len(q.Callees) == 0 {
				visit(q, path+".")
				continue
			}
			s, ok := sum(q)
			if first := firsts[s]; ok && first != "" {
				shared[path] = first
				continue
			}
			visit(q, path+".")
			if ok {
				firsts[s] = path
			}
		}
	}
	visit(root, "")
	return shared
}

// InSharedCopy reports whether path is in one of the other places, where the
// model has no namespace.
func InSharedCopy(shared map[string]string, path string) bool {
	for other := range shared {
		if path == other || strings.HasPrefix(path, other+".") {
			return true
		}
	}
	return false
}

// steadyNames are the names for reports of the questions in calls with such answers.
func steadyNames(calls []string) []string {
	var names []string
	for _, c := range calls {
		if steadyQuestion(c) != 0 {
			names = append(names, strings.TrimSuffix(c, steadyMark))
		}
	}
	slices.Sort(names)
	return slices.Compact(names)
}

func steadyTerm(question int, text string) string {
	prefix := steadyPrefix(question)
	return par(fmt.Sprintf("%d#8 :: %d#8 :: %s", prefix[0], prefix[1], text))
}
