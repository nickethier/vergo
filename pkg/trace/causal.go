package trace

import (
	"cmp"
	"errors"
	"fmt"
	"iter"
	"slices"
	"strings"
	"unicode/utf8"
)

// EventRef identifies one event in a process incarnation's local log.
type EventRef struct {
	Node string
	Seq  int
}

// Dependency declares an observed happens-before edge beyond local sequence
// and message delivery, e.g. from a durable checkpoint to a recovery event.
type Dependency struct {
	Before, After EventRef
}

type causalGraph struct {
	events []CausalEvent // indexed in canonical (node, seq) order
	in     []int
	next   [][]int
	nodes  int
}

func (g *causalGraph) edge(from, to int) {
	g.in[to]++
	g.next[from] = append(g.next[from], to)
}

// CausalOrder merges local logs, preserving local order and placing each send
// before every delivery. Input order and wall clocks are irrelevant. Missing
// suffixes and omitted edges cannot be inferred from the logs. Ordering n
// events costs O(n log n) time and O(n) space.
func CausalOrder(events []CausalEvent) ([]CausalEvent, error) {
	_, order, err := buildGraph(events, nil, nil)
	return order, err
}

func buildGraph(events []CausalEvent, final map[string]int, extra []Dependency) (*causalGraph, []CausalEvent, error) {
	if len(events) == 0 {
		return nil, nil, errors.New("trace: empty causal log")
	}
	log := slices.Clone(events)
	slices.SortFunc(log, func(a, b CausalEvent) int { return cmp.Or(strings.Compare(a.Node, b.Node), cmp.Compare(a.Seq, b.Seq)) })
	g := &causalGraph{events: log, in: make([]int, len(log)), next: make([][]int, len(log))}
	sends := make(map[string]int)
	byRef := make(map[EventRef]int)
	for i, ev := range log {
		if ev.Node == "" || !utf8.ValidString(ev.Node) || !utf8.ValidString(ev.Send) || !utf8.ValidString(ev.Receive) {
			return nil, nil, errors.New("trace: missing node or invalid UTF-8 identifier")
		}
		want := 1
		if i > 0 && log[i-1].Node == ev.Node {
			want = log[i-1].Seq + 1
			g.edge(i-1, i)
		} else {
			g.nodes++
		}
		if ev.Seq != want {
			return nil, nil, fmt.Errorf("trace: node %q sequence %d, expected %d", ev.Node, ev.Seq, want)
		}
		byRef[EventRef{ev.Node, ev.Seq}] = i
		if ev.Send != "" {
			if _, ok := sends[ev.Send]; ok {
				return nil, nil, fmt.Errorf("trace: duplicate send %q", ev.Send)
			}
			sends[ev.Send] = i
		}
		if final != nil && (i+1 == len(log) || log[i+1].Node != ev.Node) {
			if n, ok := final[ev.Node]; !ok || n != ev.Seq {
				return nil, nil, fmt.Errorf("trace: node %q final sequence %d differs from declaration %d", ev.Node, ev.Seq, n)
			}
		}
	}
	if final != nil && g.nodes != len(final) {
		return nil, nil, fmt.Errorf("trace: missing participant, observed %d of %d declared nodes", g.nodes, len(final))
	}
	for _, dep := range extra {
		from, okFrom := byRef[dep.Before]
		to, okTo := byRef[dep.After]
		if !okFrom || !okTo {
			return nil, nil, fmt.Errorf("trace: unknown event in dependency %+v", dep)
		}
		g.edge(from, to)
	}
	var ready []int
	for i, ev := range log {
		if ev.Receive != "" {
			from, ok := sends[ev.Receive]
			if !ok {
				return nil, nil, fmt.Errorf("trace: %s[%d] missing send %q", ev.Node, ev.Seq, ev.Receive)
			}
			g.edge(from, i)
		}
		if g.in[i] == 0 {
			ready = append(ready, i)
		}
	}
	// Kahn's algorithm with deterministic FIFO tie-breaking also detects cycles
	// independently of the exploration budget.
	in := slices.Clone(g.in)
	ordered := make([]CausalEvent, 0, len(log))
	for len(ready) > 0 {
		i := ready[0]
		ready = ready[1:]
		ordered = append(ordered, log[i])
		for _, j := range g.next[i] {
			in[j]--
			if in[j] == 0 {
				ready = append(ready, j)
			}
		}
	}
	if len(ordered) != len(log) {
		return nil, nil, errors.New("trace: cycle in causal log")
	}
	return g, ordered, nil
}

// orderBatches visits a validated DAG in lexicographic order. A batch is
// exhausted only if DFS ends without seeing another leaf. Looking ahead
// one leaf distinguishes reaching limit exactly from leaving work undone.
// The caller must consume each batch before advancing (storage is reused).
func (g *causalGraph) orderBatches(limit, size int) iter.Seq2[[][]int, bool] {
	size = min(size, limit)
	return func(yield func([][]int, bool) bool) {
		batch := make([][]int, 0, size)
		data := make([]int, size*len(g.in))
		seen := 0
		in := slices.Clone(g.in)
		path := make([]int, 0, len(in))

		var visit func() bool
		visit = func() bool {
			if len(path) == len(in) {
				if len(batch) == size || seen == limit {
					if !yield(batch, false) || seen == limit {
						return false
					}
					batch = batch[:0]
				}
				offset := len(batch) * len(in)
				row := data[offset : offset+len(in) : offset+len(in)]
				copy(row, path)
				batch = append(batch, row)
				seen++
				return true
			}
			for i, degree := range in {
				if degree != 0 {
					continue
				}
				in[i] = -1
				for _, j := range g.next[i] {
					in[j]--
				}
				path = append(path, i)
				if !visit() {
					return false
				}
				path = path[:len(path)-1]
				for _, j := range g.next[i] {
					in[j]++
				}
				in[i] = 0
			}
			return true
		}
		if visit() {
			yield(batch, true)
		}
	}
}
