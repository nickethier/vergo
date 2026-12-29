package trace

import (
	"context"
	"crypto/sha256"
	"encoding/json"
	"errors"
	"fmt"
	"math/big"
	"slices"
	"strings"

	"github.com/nickethier/vergo/pkg/internal/conformance"
	"github.com/nickethier/vergo/pkg/internal/quint"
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

// Pack indices least-significant first. Quint integers are arbitrary precision.
// The event count determines the number of digits, preserving a final zero.
func packOrder(order []int) string {
	var code, digit big.Int
	for _, id := range slices.Backward(order) {
		code.Lsh(&code, 6)
		code.Or(&code, digit.SetInt64(int64(id)))
	}
	return code.String()
}

// Fold over evs to take exactly one base-64 digit per event. The monitor
// starts fresh on each order. A failure freezes both folds, leaving the
// number of safe prefixes to identify the order and first unsafe event.
func exhaustiveSource(header string, items []string, orders [][]int) string {
	var b strings.Builder
	b.WriteString(header)
	fmt.Fprintf(&b, "  pure val evs: List[Event] = [%s]\n", eventLines(items))
	codes := make([]string, len(orders))
	for i, order := range orders {
		codes[i] = packOrder(order)
	}
	fmt.Fprintf(&b, "  pure val schedules: List[int] = [%s]\n", strings.Join(codes, ", "))
	fmt.Fprintf(&b, `
  type Cursor = { st: State, count: int, remaining: int }
  pure def advance(c: Cursor, unusedEvent: Event): Cursor =
    if (safe(c.st)) {
      st: update(c.st, evs[c.remaining %% 64]),
      count: c.count + 1,
      remaining: c.remaining / 64
    } else c

  pure def checkOrder(c: Cursor, code: int): Cursor =
    if (safe(c.st)) {
      val lastCursor = evs.foldl({ st: initial, count: c.count, remaining: code }, advance)
      { st: lastCursor.st, count: lastCursor.count + (if (safe(lastCursor.st)) 1 else 0), remaining: 0 }
    } else c

  var prefixes: int
  action init = prefixes' = schedules.foldl({ st: initial, count: 0, remaining: 0 }, checkOrder).count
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
	var complete bool
	width := len(items) + 1 // empty prefix plus one per event
	limits := conformance.ExhaustiveLimits()
	for batch, exhausted := range g.orderBatches(r.MaxOrders, limits.BatchSize) {
		if err := ctx.Err(); err != nil {
			return r.incomplete(err.Error()), nil
		}
		complete = exhausted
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
			var events []CausalEvent
			for _, id := range batch[index][:prefix] {
				events = append(events, g.events[id])
			}
			note := ""
			if prefix > 0 && r.Orders > 1 {
				note = fmt.Sprintf("The events can have happened in this order. It is number %d of those that Vergo tried, and the ones before it were safe.", r.Orders)
			}
			r.explainUnsafe(ctx, runner, dir, events, note)
			return r, nil
		}
		r.Orders += len(batch)
	}
	if err := ctx.Err(); err != nil {
		return r.incomplete(err.Error()), nil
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
