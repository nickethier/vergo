package mbt

import (
	"context"
	"fmt"
	"maps"
	"slices"

	"github.com/nickethier/vergo/pkg/itf"
)

// Binding associates a model action with its typed handler.
type Binding struct {
	name string
	run  func(context.Context, itf.Picks) error
}

// Bind checks the complete set of active picks against T before invoking fn.
// See itf.DecodePicks for the field mapping. Use struct{} for no picks.
//
//	type Deliver struct { ID int `quint:"id"` }
//	actions := mbt.Actions(mbt.Bind("deliver", func(ctx context.Context, a Deliver) error {
//	    return cluster.Deliver(a.ID)
//	}))
func Bind[T any](action string, fn func(context.Context, T) error) Binding {
	if fn == nil {
		return Binding{name: action}
	}
	return Binding{name: action, run: func(ctx context.Context, picks itf.Picks) error {
		args, err := itf.DecodePicks[T](picks)
		if err != nil {
			return bindError{fmt.Errorf("action %q: %w", action, err)}
		}
		return fn(ctx, args)
	}}
}

// Dispatcher implements the Step method of Driver. Embed it in a driver or
// call Step explicitly. Initialize it per driver to bind instance methods.
type Dispatcher struct {
	actions map[string]Binding
	err     error
}

// Actions builds a dispatcher. Any duplicate or invalid binding disables
// the entire dispatcher so Step fails before invoking a handler.
func Actions(bindings ...Binding) Dispatcher {
	d := Dispatcher{actions: make(map[string]Binding, len(bindings))}
	for _, b := range bindings {
		if b.name == "" || b.run == nil {
			return Dispatcher{err: fmt.Errorf("invalid binding for action %q", b.name)}
		}
		if _, ok := d.actions[b.name]; ok {
			return Dispatcher{err: fmt.Errorf("duplicate binding for action %q", b.name)}
		}
		d.actions[b.name] = b
	}
	return d
}

// Bound lists the actions that have a handler. A campaign uses it to report
// the ones that never ran.
func (d Dispatcher) Bound() []string { return slices.Sorted(maps.Keys(d.actions)) }

// Step decodes the picks and calls exactly one handler for a known action.
func (d Dispatcher) Step(ctx context.Context, action string, picks itf.Picks) error {
	if d.err != nil {
		return bindError{d.err}
	}
	b, ok := d.actions[action]
	if !ok {
		return bindError{fmt.Errorf("unbound action %q", action)}
	}
	return b.run(ctx, picks)
}

// bindError is a mistake in the test, found before any handler ran.
type bindError struct{ error }

func (e bindError) Unwrap() error { return e.error }
