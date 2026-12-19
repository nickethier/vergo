package trace

import (
	"context"
	"crypto/sha256"
	"encoding/json"
	"errors"
	"fmt"
	"slices"
	"strconv"
	"strings"

	"github.com/nickethier/vergo/internal/conformance"
	"github.com/nickethier/vergo/internal/quint"
)

var errEventBudget = errors.New("exhaustive monitor event literals exceed 1 MiB")

// Hash the checked Quint expressions, not the caller's Go representations.
// E.g. tuples, lists and sets need distinct encodings. Node+Seq indexes
// bind each expression to its local order and message dependencies.
func (g *causalGraph) render(cfg MonitorConfig) ([]string, string, error) {
	h := sha256.New()
	enc := json.NewEncoder(h)
	if err := enc.Encode(cfg); err != nil {
		return nil, "", err
	}
	items := make([]string, len(g.events))
	total := 0
	for i, ev := range g.events {
		item, err := Q(ev.Event)
		if err != nil {
			return nil, "", fmt.Errorf("trace: %s[%d]: %w", ev.Node, ev.Seq, err)
		}
		total += len(item)
		if cfg.Exhaustive && total > conformance.ExhaustiveLimits().MaxEventBytes {
			return nil, "", errEventBudget
		}
		items[i] = item
		if err := enc.Encode([]any{ev.Node, ev.Seq, ev.Send, ev.Receive, item}); err != nil {
			return nil, "", err
		}
	}
	return items, fmt.Sprintf("%x", h.Sum(nil)), nil
}

func (r Report) incomplete(reason string) Report {
	r.Status = StatusInconclusive
	r.Diagnosis = reason
	return r
}

// Use bounded batches of index lists. The monitor gets fresh initial state
// for every order. A failure freezes both folds and identifies the order
// and first unsafe event by the number of globally safe prefixes.
func exhaustiveSource(header string, items []string, orders [][]int) string {
	var b strings.Builder
	b.WriteString(header)
	fmt.Fprintf(&b, "  pure val evs: List[Event] = [%s]\n", strings.Join(items, ", "))
	var names []string
	for i, order := range orders {
		name := fmt.Sprintf("schedule_%d", i)
		names = append(names, name)
		ids := make([]string, len(order))
		for j, k := range order {
			ids[j] = strconv.Itoa(k)
		}
		fmt.Fprintf(&b, "  pure val %s: List[int] = [%s]\n", name, strings.Join(ids, ", "))
	}
	fmt.Fprintf(&b, "  pure val schedules: List[List[int]] = [%s]\n", strings.Join(names, ", "))
	fmt.Fprintf(&b, `
  type Cursor = { st: State, count: int }
  pure def advance(c: Cursor, idx: int): Cursor =
    if (safe(c.st)) { st: update(c.st, evs[idx]), count: c.count + 1 } else c

  pure def checkOrder(c: Cursor, ids: List[int]): Cursor =
    if (safe(c.st)) {
      val lastCursor = ids.foldl({ st: initial, count: c.count }, advance)
      { st: lastCursor.st, count: lastCursor.count + (if (safe(lastCursor.st)) 1 else 0) }
    } else c

  var prefixes: int
  action init = prefixes' = schedules.foldl({ st: initial, count: 0 }, checkOrder).count
  action step = prefixes' = prefixes
  val alive = prefixes == %d
}
`, len(orders)*(len(items)+1))
	return b.String()
}

func (g *causalGraph) exhaustive(ctx context.Context, runner *quint.Runner, dir string, items []string, r Report) (Report, error) {
	header, err := monitorHeader(dir, r.Spec, r.Module)
	if err != nil {
		return r, err
	}
	orders, complete := g.orders(r.MaxOrders)
	width := len(items) + 1 // empty prefix plus one per event
	limits := conformance.ExhaustiveLimits()
	for batch := range slices.Chunk(orders, limits.BatchSize) {
		src := exhaustiveSource(header, items, batch)
		if len(src) > limits.MaxSourceBytes {
			return r.incomplete("exhaustive monitor source exceeds 2 MiB"), nil
		}
		sim, err := runCheck(ctx, runner, dir, src, 1, r)
		if err != nil {
			if ctx.Err() != nil {
				return r.incomplete(ctx.Err().Error()), nil
			}
			return r, err
		}
		count, err := monitorCount(sim, len(batch)*width)
		if err != nil {
			return r, err
		}
		if sim.Status == "refuted" {
			index, prefix := count/width, count%width
			// Every order starts in the same deterministic state.
			if prefix == 0 && r.Orders+index != 0 {
				return r, errors.New("trace: inconsistent initial monitor verdict across orders")
			}
			r.Status, r.FailingSegment = StatusRefuted, 0
			r.Orders += index + 1
			r.Diagnosis = "monitor unsafe in initial state"
			if prefix > 0 {
				var path []string
				for _, id := range batch[index][:prefix] {
					ev := g.events[id]
					r.Witness = append(r.Witness, EventRef{ev.Node, ev.Seq})
					path = append(path, fmt.Sprintf("%s[%d]", ev.Node, ev.Seq))
				}
				r.Diagnosis = fmt.Sprintf("monitor %s unsafe in order %d at prefix %s %s", r.Module, r.Orders, strings.Join(path, " -> "), items[batch[index][prefix-1]])
			}
			return r, nil
		}
		r.Orders += len(batch)
	}
	if !complete {
		return r.incomplete(fmt.Sprintf("reached MaxOrders=%d with unexplored causal orders", r.MaxOrders)), nil
	}
	if r.Orders == 0 {
		return r, errors.New("trace: missing causal orders")
	}
	r.Status, r.Exhausted = StatusPassed, true
	return r, nil
}
