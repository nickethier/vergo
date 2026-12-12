// Package itf reads Quint MBT states and the ITF value subset used by this track.
package itf

import (
	"encoding/json"
	"fmt"
	"io"
	"math/big"
	"strings"
)

type Picks map[string]any

type State struct {
	Action string
	Picks  Picks
	Fields map[string]any
}

type Trace []State

func Read(r io.Reader) (Trace, error) {
	var doc struct {
		Meta   struct{ Format, Status string } `json:"#meta"`
		States []map[string]any                `json:"states"`
	}
	d := json.NewDecoder(r)
	d.UseNumber()
	if err := d.Decode(&doc); err != nil {
		return nil, err
	}
	if err := d.Decode(new(any)); err != io.EOF {
		return nil, fmt.Errorf("trailing data after ITF document")
	}
	if doc.Meta.Format != "ITF" || doc.Meta.Status != "ok" || len(doc.States) == 0 {
		return nil, fmt.Errorf("expected nonempty successful ITF trace, got %q/%q with %d states", doc.Meta.Format, doc.Meta.Status, len(doc.States))
	}
	out := make(Trace, 0, len(doc.States))
	for i, raw := range doc.States {
		s, err := readState(raw)
		if err != nil {
			return nil, fmt.Errorf("state %d: %w", i, err)
		}
		out = append(out, s)
	}
	return out, nil
}

func readState(raw map[string]any) (State, error) {
	action, _ := raw["mbt::actionTaken"].(string)
	picks, ok := raw["mbt::nondetPicks"].(map[string]any)
	if action == "" || !ok {
		return State{}, fmt.Errorf("missing MBT action or picks")
	}
	s := State{action, make(Picks), make(map[string]any)}
	for name, p := range picks {
		option, _ := p.(map[string]any)
		switch option["tag"] {
		case "None":
		case "Some":
			value, ok := option["value"]
			if !ok {
				return State{}, fmt.Errorf("pick %q missing value", name)
			}
			v, err := decode(value)
			if err != nil {
				return State{}, fmt.Errorf("pick %q: %w", name, err)
			}
			s.Picks[name] = v
		default:
			return State{}, fmt.Errorf("invalid pick option %q", name)
		}
	}
	for k, v := range raw {
		switch k {
		case "#meta", "mbt::actionTaken", "mbt::nondetPicks":
			continue
		}
		value, err := decode(v)
		if err != nil {
			return State{}, fmt.Errorf("field %q: %w", k, err)
		}
		s.Fields[k] = value
	}
	return s, nil
}

// decode maps ITF integer, record, list and string-key map values to JSON-like
// Go values without narrowing integers to float64 or even to uint64.
func decode(v any) (any, error) {
	switch x := v.(type) {
	case map[string]any:
		if raw, ok := x["#bigint"]; ok && len(x) == 1 {
			if s, ok := raw.(string); ok {
				if n, ok := new(big.Int).SetString(s, 10); ok {
					return json.Number(n.String()), nil
				}
			}
			return nil, fmt.Errorf("invalid #bigint")
		}
		if raw, ok := x["#map"]; ok && len(x) == 1 {
			pairs, ok := raw.([]any)
			if !ok {
				return nil, fmt.Errorf("invalid #map")
			}
			out := make(map[string]any, len(pairs))
			for _, p := range pairs {
				pair, ok := p.([]any)
				if !ok || len(pair) != 2 {
					return nil, fmt.Errorf("invalid #map pair")
				}
				key, ok := pair[0].(string)
				if !ok {
					return nil, fmt.Errorf("only string #map keys supported")
				}
				if _, exists := out[key]; exists {
					return nil, fmt.Errorf("duplicate #map key %q", key)
				}
				value, err := decode(pair[1])
				if err != nil {
					return nil, err
				}
				out[key] = value
			}
			return out, nil
		}
		for key, value := range x {
			if strings.HasPrefix(key, "#") {
				return nil, fmt.Errorf("unsupported ITF tag %q", key)
			}
			item, err := decode(value)
			if err != nil {
				return nil, err
			}
			x[key] = item
		}
	case []any:
		for i, value := range x {
			item, err := decode(value)
			if err != nil {
				return nil, err
			}
			x[i] = item
		}
	}
	return v, nil
}
