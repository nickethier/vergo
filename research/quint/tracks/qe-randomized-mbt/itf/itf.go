// Package itf decodes Quint's Informal Trace Format (ITF) into plain Go values
// that can be compared field-by-field against a system under test.
//
// Decoding is lossless for integers (json.Number, never float64) and canonical
// for unordered collections:
//
//	#bigint         -> json.Number
//	#set            -> []any sorted by canonical JSON (so Go drivers compare sorted slices)
//	#tup            -> []any
//	#map            -> map[string]any (non-string keys are keyed by their canonical JSON)
//	record/variant  -> map[string]any (a Quint sum type is {"tag": ..., "value": ...})
//	#unserializable -> error
package itf

import (
	"encoding/json"
	"fmt"
	"io"
	"math/big"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"
)

// Step is one state of a trace with the MBT metadata split out.
type Step struct {
	Index  int
	Action string // mbt::actionTaken
	Picks  Picks  // mbt::nondetPicks, only the picks that were Some
	Fields map[string]any
}

// Trace is one execution; Steps[0] is the init state.
type Trace struct {
	Path  string
	Steps []Step
}

// Read decodes one successful MBT trace.
func Read(r io.Reader) (Trace, error) {
	var doc struct {
		Meta   struct{ Format, Status string } `json:"#meta"`
		States []map[string]any                `json:"states"`
	}
	d := json.NewDecoder(r)
	d.UseNumber()
	if err := d.Decode(&doc); err != nil {
		return Trace{}, err
	}
	if d.More() {
		return Trace{}, fmt.Errorf("trailing data after ITF document")
	}
	if doc.Meta.Format != "ITF" || doc.Meta.Status != "ok" || len(doc.States) == 0 {
		return Trace{}, fmt.Errorf("expected nonempty successful ITF trace, got %q/%q with %d states", doc.Meta.Format, doc.Meta.Status, len(doc.States))
	}
	tr := Trace{Steps: make([]Step, 0, len(doc.States))}
	for i, raw := range doc.States {
		s, err := readStep(i, raw)
		if err != nil {
			return Trace{}, fmt.Errorf("state %d: %w", i, err)
		}
		tr.Steps = append(tr.Steps, s)
	}
	return tr, nil
}

var seqRE = regexp.MustCompile(`(\d+)\.itf\.json$`)

// ReadDir reads every *.itf.json in dir, ordered by the numeric {seq} in the name.
func ReadDir(dir string) ([]Trace, error) {
	paths, err := filepath.Glob(filepath.Join(dir, "*.itf.json"))
	if err != nil {
		return nil, err
	}
	seq := func(p string) int {
		m := seqRE.FindStringSubmatch(filepath.Base(p))
		if m == nil {
			return -1
		}
		n, _ := strconv.Atoi(m[1])
		return n
	}
	sort.Slice(paths, func(i, j int) bool { return seq(paths[i]) < seq(paths[j]) })
	out := make([]Trace, 0, len(paths))
	for _, p := range paths {
		f, err := os.Open(p)
		if err != nil {
			return nil, err
		}
		tr, err := Read(f)
		f.Close()
		if err != nil {
			return nil, fmt.Errorf("%s: %w", filepath.Base(p), err)
		}
		tr.Path = p
		out = append(out, tr)
	}
	return out, nil
}

func readStep(index int, raw map[string]any) (Step, error) {
	action, _ := raw["mbt::actionTaken"].(string)
	picks, ok := raw["mbt::nondetPicks"].(map[string]any)
	if action == "" || !ok {
		return Step{}, fmt.Errorf("missing MBT action or picks (run quint with --mbt)")
	}
	s := Step{Index: index, Action: action, Picks: Picks{}, Fields: map[string]any{}}
	for name, p := range picks {
		option, _ := p.(map[string]any)
		switch option["tag"] {
		case "None":
		case "Some":
			v, err := decode(option["value"])
			if err != nil {
				return Step{}, fmt.Errorf("pick %q: %w", name, err)
			}
			s.Picks[name] = v
		default:
			return Step{}, fmt.Errorf("invalid pick option %q", name)
		}
	}
	for k, v := range raw {
		switch k {
		case "#meta", "mbt::actionTaken", "mbt::nondetPicks":
			continue
		}
		value, err := decode(v)
		if err != nil {
			return Step{}, fmt.Errorf("field %q: %w", k, err)
		}
		s.Fields[k] = value
	}
	return s, nil
}

func decode(v any) (any, error) {
	switch x := v.(type) {
	case map[string]any:
		if len(x) == 1 {
			for tag, raw := range x {
				switch tag {
				case "#bigint":
					s, _ := raw.(string)
					n, ok := new(big.Int).SetString(s, 10)
					if !ok {
						return nil, fmt.Errorf("invalid #bigint %v", raw)
					}
					return json.Number(n.String()), nil
				case "#tup":
					return decodeList(raw)
				case "#set":
					items, err := decodeList(raw)
					if err != nil {
						return nil, err
					}
					sort.Slice(items, func(i, j int) bool { return Canon(items[i]) < Canon(items[j]) })
					return items, nil
				case "#map":
					return decodeMap(raw)
				case "#unserializable":
					return nil, fmt.Errorf("unserializable value %v", raw)
				}
			}
		}
		out := make(map[string]any, len(x))
		for key, value := range x {
			if strings.HasPrefix(key, "#") {
				return nil, fmt.Errorf("unsupported ITF tag %q", key)
			}
			item, err := decode(value)
			if err != nil {
				return nil, err
			}
			out[key] = item
		}
		return out, nil
	case []any:
		return decodeList(x)
	}
	return v, nil
}

func decodeList(raw any) ([]any, error) {
	items, ok := raw.([]any)
	if !ok {
		return nil, fmt.Errorf("expected array, got %T", raw)
	}
	out := make([]any, len(items))
	for i, it := range items {
		d, err := decode(it)
		if err != nil {
			return nil, err
		}
		out[i] = d
	}
	return out, nil
}

func decodeMap(raw any) (map[string]any, error) {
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
		k, err := decode(pair[0])
		if err != nil {
			return nil, err
		}
		v, err := decode(pair[1])
		if err != nil {
			return nil, err
		}
		key, isString := k.(string)
		if !isString {
			key = Canon(k)
		}
		if _, dup := out[key]; dup {
			return nil, fmt.Errorf("duplicate #map key %q", key)
		}
		out[key] = v
	}
	return out, nil
}

// Canon is the canonical JSON text of a decoded value (map keys sorted by encoding/json).
func Canon(v any) string { b, _ := json.Marshal(v); return string(b) }
