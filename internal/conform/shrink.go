package conform

import (
	"errors"
	"math/big"
	"slices"
)

// Example contains only concrete inputs. Each trial must derive its own
// pre-states, admission checks and observations from scratch.
type Example struct {
	Initial []string
	Actions []Action
}

// Minimize searches for a stable reduction, trying contiguous deletions
// before individual scalar simplifications. The callback decides admission
// and failure identity. Every invocation consumes budget, even a rejection.
func Minimize(x Example, budget int, accept func(Example) (bool, error)) (Example, int, error) {
	attempts := 0
	if budget < 1 {
		return x, 0, errors.New("expected a positive shrink budget")
	}
	try := func(y Example) (bool, error) {
		attempts++
		ok, err := accept(y)
		if ok && err == nil {
			x = y
		}
		return ok, err
	}
	for width := len(x.Actions) / 2; width > 0; width /= 2 {
		for i := 0; i+width <= len(x.Actions) && width < len(x.Actions) && attempts < budget; {
			y := x
			y.Actions = slices.Concat(x.Actions[:i], x.Actions[i+width:])
			ok, err := try(y)
			if err != nil {
				return x, attempts, err
			}
			if !ok {
				i++
			}
		}
	}
	for i := -1; i < len(x.Actions) && attempts < budget; i++ {
		values := x.Initial
		if i >= 0 {
			values = x.Actions[i].Args
		}
		for j, v := range values {
			for _, s := range smaller(v) {
				if attempts >= budget {
					return x, attempts, nil
				}
				y := x
				ys := slices.Clone(values)
				ys[j] = s
				if i < 0 {
					y.Initial = ys
				} else {
					y.Actions = slices.Clone(x.Actions)
					y.Actions[i].Args = ys
				}
				ok, err := try(y)
				if err != nil {
					return x, attempts, err
				}
				if ok {
					values = ys
					break
				}
			}
		}
	}
	return x, attempts, nil
}

// Try the smallest magnitudes first, including the signed 64-bit endpoint.
func smaller(s string) []string {
	switch s {
	case "true":
		return []string{"false"}
	case "false", "0":
		return nil
	}
	n, ok := new(big.Int).SetString(s, 10)
	if !ok {
		return nil
	}
	var out []string
	for n.Sign() != 0 {
		n.Quo(n, big.NewInt(2))
		out = append(out, n.String())
	}
	slices.Reverse(out)
	return out
}

// Contains applies the same typed domain bounds as generation.
func (d Domain) Contains(p Plan, c Case) (bool, error) {
	if err := p.ValidateCase(c); err != nil {
		return false, err
	}
	if d.Bounds == nil {
		return true, nil
	}
	axes, _, err := d.axes(p)
	if err != nil {
		return false, err
	}
	for i, a := range axes {
		v := rank(c.Inputs[i])
		if v.Cmp(a.lo) < 0 || v.Cmp(a.hi) > 0 {
			return false, nil
		}
	}
	return true, nil
}
