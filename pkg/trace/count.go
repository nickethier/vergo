package trace

import (
	"context"
	"errors"
	"math/bits"

	"github.com/nickethier/vergo/pkg/internal/conformance"
)

var errGraphBudget = errors.New("exhaustive mode allows at most 64 events and 4096 explicit dependencies")

func (cfg MonitorConfig) validateExhaustive(n int) error {
	if !cfg.Exhaustive || cfg.FinalSeq == nil || cfg.MaxOrders < 1 || cfg.MaxOrders > 4096 {
		return errors.New("trace: exhaustive mode requires FinalSeq and MaxOrders between 1 and 4096")
	}
	limits := conformance.ExhaustiveLimits()
	// The counting mask and packed Quint indices both require at most 64 events.
	if n > 64 || n > limits.MaxEvents || len(cfg.Dependencies) > limits.MaxDependencies {
		return errGraphBudget
	}
	return nil
}

// OrderCount is the number of causal orders if Exact, or a lower bound otherwise.
type OrderCount struct {
	Orders int
	Exact  bool
}

// CountCausalOrders estimates the work of an exhaustive Monitor before running
// Quint. Supply Exhaustive, FinalSeq, Dependencies and MaxOrders as for Monitor.
// If more than MaxOrders are possible, it returns MaxOrders+1 and Exact=false.
// It validates the graph only, ignoring event payloads, Spec and Module.
// Even an exact count says nothing about safety. A search over budget can
// still refute the monitor. On error the count is unusable.
func CountCausalOrders(ctx context.Context, events []CausalEvent, cfg MonitorConfig) (OrderCount, error) {
	if err := ctx.Err(); err != nil {
		return OrderCount{}, err
	}
	if err := cfg.validateExhaustive(len(events)); err != nil {
		return OrderCount{}, err
	}
	g, _, err := buildGraph(events, cfg.FinalSeq, cfg.Dependencies)
	if err != nil {
		return OrderCount{}, err
	}

	// One bit per event. Count each suffix once per remaining set. This is
	// valid for counting because eligibility depends only on predecessors.
	// Monitor states and prefix safety can differ even for identical sets.
	pred := make([]uint64, len(events))
	for i, out := range g.next {
		for _, j := range out {
			pred[j] |= 1 << i
		}
	}
	memo := map[uint64]int{0: 1}
	var count func(uint64, int) (int, error)
	count = func(left uint64, budget int) (int, error) {
		if err := ctx.Err(); err != nil {
			return 0, err
		}
		if n, ok := memo[left]; ok {
			return n, nil
		}
		total := 0
		for bitsLeft := left; bitsLeft != 0; bitsLeft &= bitsLeft - 1 {
			i := bits.TrailingZeros64(bitsLeft)
			if pred[i]&left != 0 {
				continue
			}
			n, err := count(left&^(1<<i), budget-total)
			if err != nil {
				return 0, err
			}
			total += n
			if total > budget {
				// Propagate the cutoff without memoizing a partial count.
				return budget + 1, nil
			}
		}
		memo[left] = total
		return total, nil
	}
	n, err := count(uint64(1)<<len(events)-1, cfg.MaxOrders)
	if err != nil {
		return OrderCount{}, err
	}
	return OrderCount{Orders: n, Exact: n <= cfg.MaxOrders}, nil
}
