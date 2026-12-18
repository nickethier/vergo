// Package itf reads Quint traces in the Informal Trace Format.
package itf

import (
	"bytes"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"io"
	"math/big"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"unicode/utf8"
)

type Trace struct {
	Meta   map[string]any
	Vars   []string
	States []State
}

// ExecutionSHA256 identifies an execution within the same model by its
// ordered actions, active picks and state variables. Indexes and trace
// metadata are ignored. Use NamedTrace.SHA256 for byte-level freshness.
func (t *Trace) ExecutionSHA256() string {
	h := sha256.New()
	for _, s := range t.States {
		fmt.Fprintln(h, formatValue([]any{s.Action, s.Picks.values, s.Vars}))
	}
	return fmt.Sprintf("%x", h.Sum(nil))
}

type State struct {
	Index  int
	Action string
	Picks  Picks
	Vars   map[string]any
}

type NamedTrace struct {
	Name   string
	Path   string
	SHA256 string
	Trace  *Trace
}

type Set struct{ Elements []any }
type Tuple struct{ Elements []any }
type MapEntry struct{ Key, Value any }
type Map struct{ Entries []MapEntry }
type Variant struct {
	Tag   string
	Value any
}

func (v Variant) IsUnit() bool {
	t, ok := v.Value.(Tuple)
	return ok && len(t.Elements) == 0
}

// Read the envelope and metadata explicitly. The default encoding/json
// behavior merges duplicate keys and case aliases, which can hide a stale
// #meta.vergo binding behind a second header. Decode the state array once.
func object(dec *json.Decoder, field func(string) error) error {
	token, err := dec.Token()
	if err != nil {
		return err
	}
	if token != json.Delim('{') {
		return fmt.Errorf("expected an object")
	}
	seen := make(map[string]bool)
	for dec.More() {
		key, err := dec.Token()
		if err != nil {
			return err
		}
		name := key.(string)
		if seen[name] {
			return fmt.Errorf("duplicate key %q", name)
		}
		seen[name] = true
		if err := field(name); err != nil {
			return fmt.Errorf("%s: %w", name, err)
		}
	}
	_, err = dec.Token()
	return err
}

func metadata(dec *json.Decoder, top bool) (map[string]any, error) {
	fields := make(map[string]any)
	err := object(dec, func(name string) error {
		if top && strings.EqualFold(name, "vergo") {
			if name != "vergo" {
				return fmt.Errorf("expected lowercase vergo")
			}
			value, err := metadata(dec, false)
			fields[name] = value
			return err
		}
		var value any
		if err := dec.Decode(&value); err != nil {
			return err
		}
		fields[name] = value
		return nil
	})
	return fields, err
}

func Parse(data []byte) (*Trace, error) {
	if !utf8.Valid(data) {
		return nil, fmt.Errorf("decode ITF: invalid UTF-8")
	}
	var raw struct {
		Meta   map[string]any
		Vars   []string
		States []map[string]any
	}
	dec := json.NewDecoder(bytes.NewReader(data))
	dec.UseNumber()
	err := object(dec, func(name string) error {
		switch name {
		case "#meta":
			var err error
			raw.Meta, err = metadata(dec, true)
			return err
		case "vars":
			return dec.Decode(&raw.Vars)
		case "states":
			return dec.Decode(&raw.States)
		default:
			if strings.EqualFold(name, "#meta") || strings.EqualFold(name, "vars") || strings.EqualFold(name, "states") {
				return fmt.Errorf("expected lowercase ITF field")
			}
			var ignored json.RawMessage
			return dec.Decode(&ignored)
		}
	})
	if err != nil {
		return nil, fmt.Errorf("decode ITF: %w", err)
	}
	if _, err := dec.Token(); err != io.EOF {
		if err != nil {
			return nil, fmt.Errorf("after ITF trace: %w", err)
		}
		return nil, fmt.Errorf("trailing JSON after ITF trace")
	}
	if format, ok := raw.Meta["format"]; ok && format != "ITF" {
		return nil, fmt.Errorf("ITF metadata format must be %q", "ITF")
	}
	if raw.States == nil {
		return nil, fmt.Errorf("ITF trace requires a states array")
	}
	trace := &Trace{Meta: raw.Meta, Vars: raw.Vars, States: make([]State, 0, len(raw.States))}
	for i, obj := range raw.States {
		state, err := decodeState(i, obj)
		if err != nil {
			return nil, fmt.Errorf("state %d: %w", i, err)
		}
		trace.States = append(trace.States, state)
	}
	return trace, nil
}

func decodeState(i int, obj map[string]any) (State, error) {
	s := State{Index: i, Vars: make(map[string]any)}
	if obj == nil {
		return s, fmt.Errorf("expected an object")
	}
	for _, k := range sortedKeys(obj) {
		raw := obj[k]
		if k == "#meta" {
			meta, ok := raw.(map[string]any)
			if !ok {
				return s, fmt.Errorf("#meta must be an object")
			}
			if index, exists := meta["index"]; exists {
				number, ok := index.(json.Number)
				if !ok {
					return s, fmt.Errorf("#meta.index must be a non-negative int")
				}
				n, err := strconv.Atoi(number.String())
				if err != nil || n < 0 {
					return s, fmt.Errorf("#meta.index must be a non-negative int")
				}
				s.Index = n
			}
			continue
		}
		value, err := decodeValue(raw)
		if err != nil {
			return s, fmt.Errorf("%s: %w", k, err)
		}
		switch k {
		case "mbt::actionTaken":
			var ok bool
			s.Action, ok = value.(string)
			if !ok {
				return s, fmt.Errorf("%s must be a string", k)
			}
		case "mbt::nondetPicks":
			values, ok := value.(map[string]any)
			if !ok {
				return s, fmt.Errorf("%s must be a string-keyed map", k)
			}
			s.Picks = newPicks(values)
		default:
			s.Vars[k] = value
		}
	}
	return s, nil
}

func decodeValue(v any) (any, error) {
	switch v := v.(type) {
	case json.Number:
		return parseInteger(v.String())
	case []any:
		return decodeElements(v)
	case map[string]any:
		if _, ok := v["#unserializable"]; ok {
			return nil, fmt.Errorf("unsupported ITF value #unserializable")
		}
		for _, tag := range []string{"#bigint", "#set", "#tup", "#map"} {
			raw, ok := v[tag]
			if !ok {
				continue
			}
			if len(v) != 1 {
				return nil, fmt.Errorf("%s must be the only key in an ITF wrapper", tag)
			}
			if tag == "#bigint" {
				text, ok := raw.(string)
				if !ok {
					return nil, fmt.Errorf("#bigint requires a decimal string")
				}
				return parseInteger(text)
			}
			list, ok := raw.([]any)
			if !ok {
				return nil, fmt.Errorf("%s requires an array", tag)
			}
			if tag == "#map" {
				return decodeMap(list)
			}
			elements, err := decodeElements(list)
			if err != nil {
				return nil, err
			}
			if tag == "#set" {
				return sortedSet(elements), nil
			}
			return Tuple{elements}, nil
		}
		if tag, ok := v["tag"].(string); ok && len(v) == 2 {
			if raw, ok := v["value"]; ok {
				value, err := decodeValue(raw)
				return Variant{tag, value}, err
			}
		}
		obj := make(map[string]any, len(v))
		for _, k := range sortedKeys(v) {
			value, err := decodeValue(v[k])
			if err != nil {
				return nil, fmt.Errorf("%s: %w", k, err)
			}
			obj[k] = value
		}
		return obj, nil
	default:
		return v, nil
	}
}

func parseInteger(s string) (*big.Int, error) {
	n, ok := new(big.Int).SetString(s, 10)
	if !ok {
		return nil, fmt.Errorf("invalid decimal integer %q", s)
	}
	return n, nil
}

func decodeElements(list []any) ([]any, error) {
	elements := make([]any, len(list))
	for i, raw := range list {
		v, err := decodeValue(raw)
		if err != nil {
			return nil, fmt.Errorf("element %d: %w", i, err)
		}
		elements[i] = v
	}
	return elements, nil
}

func decodeMap(list []any) (any, error) {
	entries := make([]MapEntry, len(list))
	for i, raw := range list {
		pair, ok := raw.([]any)
		if !ok || len(pair) != 2 {
			return nil, fmt.Errorf("#map entry %d must be a key/value pair", i)
		}
		values, err := decodeElements(pair)
		if err != nil {
			return nil, fmt.Errorf("#map entry %d: %w", i, err)
		}
		entries[i] = MapEntry{values[0], values[1]}
	}
	return normalizeMap(entries)
}

func ReadFile(path string) (*Trace, error) {
	trace, _, err := readFileDigest(path)
	return trace, err
}

func readFileDigest(path string) (*Trace, string, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, "", err
	}
	trace, err := Parse(data)
	if err != nil {
		return nil, "", fmt.Errorf("%s: %w", path, err)
	}
	return trace, fmt.Sprintf("%x", sha256.Sum256(data)), nil
}

const traceSuffix = ".itf.json"

// ReadDir reads trace files in sequence order, then unnumbered files in name order.
func ReadDir(dir string) ([]NamedTrace, error) {
	files, err := os.ReadDir(dir)
	if err != nil {
		return nil, err
	}
	type namedFile struct {
		name string
		seq  *big.Int
	}
	var names []namedFile
	for _, file := range files {
		if !strings.HasSuffix(file.Name(), traceSuffix) {
			continue
		}
		if !file.Type().IsRegular() {
			return nil, fmt.Errorf("non-regular ITF trace entry %q", file.Name())
		}
		name := strings.TrimSuffix(file.Name(), traceSuffix)
		end := len(name)
		start := end
		for start > 0 && name[start-1] >= '0' && name[start-1] <= '9' {
			start--
		}
		seq, _ := new(big.Int).SetString(name[start:], 10)
		names = append(names, namedFile{name, seq})
	}
	sort.Slice(names, func(i, j int) bool {
		a, b := names[i], names[j]
		if a.seq != nil && b.seq != nil {
			if cmp := a.seq.Cmp(b.seq); cmp != 0 {
				return cmp < 0
			}
		} else if (a.seq == nil) != (b.seq == nil) {
			return a.seq != nil
		}
		return a.name < b.name
	})
	traces := make([]NamedTrace, 0, len(names))
	for _, file := range names {
		path := filepath.Join(dir, file.name+traceSuffix)
		trace, sum, err := readFileDigest(path)
		if err != nil {
			return nil, err
		}
		traces = append(traces, NamedTrace{file.name, path, sum, trace})
	}
	return traces, nil
}

func sortedKeys[V any](m map[string]V) []string {
	keys := make([]string, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	return keys
}
