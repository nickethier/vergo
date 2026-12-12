// Package mbt replays Quint actions and checks the observable state after each action.
package mbt

import (
	"bytes"
	"encoding/json"
	"fmt"
	"reflect"
	"slices"
	"strings"

	"github.com/nickethier/vergo/research/quint/tracks/qa-forward-mbt/itf"
)

// Driver maps model actions to SUT operations. Snapshot must marshal to a JSON
// object shaped like the model variables; use tags for model field names.
type Driver[S any] interface {
	Reset(picks itf.Picks) error
	Step(action string, picks itf.Picks) error
	Snapshot() S
}

type Mismatch struct {
	Index  int
	Action string
	Picks  itf.Picks
	Fields []string
}

func (e *Mismatch) Error() string {
	return fmt.Sprintf("step %d %s %v: %s", e.Index, e.Action, e.Picks, strings.Join(e.Fields, "; "))
}

func Replay[S any](trace itf.Trace, driver Driver[S]) error {
	if len(trace) == 0 {
		return fmt.Errorf("empty trace")
	}
	for i, step := range trace {
		var err error
		if i == 0 {
			err = driver.Reset(step.Picks)
		} else {
			err = driver.Step(step.Action, step.Picks)
		}
		if err != nil {
			return fmt.Errorf("step %d %s %v: %w", i, step.Action, step.Picks, err)
		}
		raw, err := json.Marshal(driver.Snapshot())
		if err != nil {
			return fmt.Errorf("step %d snapshot: %w", i, err)
		}
		d := json.NewDecoder(bytes.NewReader(raw))
		d.UseNumber()
		var got map[string]any
		if err := d.Decode(&got); err != nil {
			return fmt.Errorf("step %d snapshot: %w", i, err)
		}
		if fields := diff("", step.Fields, got, nil); len(fields) != 0 {
			return &Mismatch{i, step.Action, step.Picks, fields}
		}
	}
	return nil
}

func diff(path string, want, got any, dst []string) []string {
	w, wok := want.(map[string]any)
	g, gok := got.(map[string]any)
	if wok && gok {
		keys := make([]string, 0, len(w)+len(g))
		for k := range w {
			keys = append(keys, k)
		}
		for k := range g {
			if _, ok := w[k]; !ok {
				keys = append(keys, k)
			}
		}
		slices.Sort(keys)
		for _, k := range keys {
			field := k
			if path != "" {
				field = path + "." + k
			}
			wv, wp := w[k]
			gv, gp := g[k]
			switch {
			case !wp:
				dst = append(dst, fmt.Sprintf("%s: unexpected %s", field, display(gv)))
			case !gp:
				dst = append(dst, fmt.Sprintf("%s: missing; want %s", field, display(wv)))
			default:
				dst = diff(field, wv, gv, dst)
			}
		}
		return dst
	}
	if !reflect.DeepEqual(want, got) {
		dst = append(dst, fmt.Sprintf("%s: want %s, got %s", path, display(want), display(got)))
	}
	return dst
}

func display(v any) string { b, _ := json.Marshal(v); return string(b) }
