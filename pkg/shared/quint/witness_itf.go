package quint

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math/big"
	"reflect"
	"slices"
	"strings"
	"unicode/utf8"

	"github.com/nickethier/vergo/pkg/itf"
)

// MaxWitnessBytes limits each witness document before decoding.
const MaxWitnessBytes = 8 << 20

// ValidateWitnessITF checks a Quint 0.35 Apalache observation witness and
// returns its final step, counting the initial state as zero. Support only
// typed state vectors in the bounded witness subset. During generation compare
// every value to the same invocation's Quint IR trace. Offline callers may
// omit trace only when independently checking the persisted byte digest.
func ValidateWitnessITF(rawITF []byte, trace json.RawMessage, maxSteps int) (int, error) {
	if len(trace) > MaxWitnessBytes {
		return 0, errors.New("witness exceeds 8 MiB")
	}
	obj, tr, err := readWitness(rawITF, maxSteps, "#bigint", "#set")
	if err != nil {
		return 0, err
	}
	states, _ := obj["states"].([]any)
	step := len(tr.States) - 1
	types, _ := tr.Meta["varTypes"].(map[string]any)
	if len(obj) != 3 || tr.Meta["format"] != "ITF" || len(tr.Vars) == 0 || len(types) != len(tr.Vars) {
		return 0, errors.New("invalid Apalache witness header")
	}
	for k := range tr.Meta {
		switch k {
		case "format", "varTypes":
		case "format-description", "description":
			if _, ok := tr.Meta[k].(string); !ok {
				return 0, fmt.Errorf("invalid witness metadata %q", k)
			}
		default:
			return 0, fmt.Errorf("unexpected witness metadata %q", k)
		}
	}
	schema := make(map[string]*witnessType)
	for _, name := range tr.Vars {
		if name == "" || schema[name] != nil || types[name] == nil {
			return 0, fmt.Errorf("invalid witness variable %q", name)
		}
		decl, _ := types[name].(string)
		typ, err := parseWitnessType(decl)
		if err != nil {
			return 0, fmt.Errorf("step 0 variable %s: unsupported witness type %q: %w", name, decl, err)
		}
		schema[name] = typ
	}

	var records []any
	if trace != nil {
		ir, err := witnessJSON(trace)
		if err != nil {
			return 0, fmt.Errorf("witness IR: %w", err)
		}
		records, _ = ir.([]any)
		if len(records) != len(states) {
			return 0, errors.New("witness IR and ITF lengths differ")
		}
	}
	for i, s := range tr.States {
		raw, _ := states[i].(map[string]any)
		meta, _ := raw["#meta"].(map[string]any)
		if len(meta) != 1 || meta["index"] == nil || s.Index != i || len(s.Vars) != len(types) || len(raw) != len(types)+1 {
			return 0, fmt.Errorf("invalid witness state %d or index", i)
		}
		for _, name := range tr.Vars {
			if err := schema[name].check(s.Vars[name], name); err != nil {
				return 0, fmt.Errorf("step %d: %w", i, err)
			}
		}
		if trace != nil {
			snapshot, err := decodeWitnessIR(records[i], "state")
			if err != nil {
				return 0, fmt.Errorf("witness IR step %d: %w", i, err)
			}
			diffs, err := itf.DiffState(s.Vars, snapshot, nil)
			if err != nil {
				return 0, fmt.Errorf("witness IR step %d: %w", i, err)
			}
			if len(diffs) != 0 {
				return 0, fmt.Errorf("witness IR does not match ITF at step %d: %s", i, diffs[0])
			}
		}
	}
	return step, nil
}

// readWitness decodes a witness of at most maxSteps steps. Its values may use
// only the given tags.
func readWitness(raw []byte, maxSteps int, tags ...string) (map[string]any, *itf.Trace, error) {
	if len(raw) > MaxWitnessBytes {
		return nil, nil, errors.New("witness exceeds 8 MiB")
	}
	doc, err := witnessJSON(raw)
	if err != nil {
		return nil, nil, fmt.Errorf("witness ITF: %w", err)
	}
	obj, _ := doc.(map[string]any)
	states, _ := obj["states"].([]any)
	if len(states) == 0 || len(states)-1 > maxSteps {
		return nil, nil, errors.New("invalid witness length")
	}
	for i, state := range states {
		if err := checkWitnessEncoding(state, "state", tags); err != nil {
			return nil, nil, fmt.Errorf("step %d: %w", i, err)
		}
	}
	tr, err := itf.Parse(raw)
	if err != nil {
		return nil, nil, err
	}
	if len(states) != len(tr.States) {
		return nil, nil, errors.New("invalid witness length")
	}
	return obj, tr, nil
}

// ValidateGointWitness checks a goint observation witness and returns its final
// step, counting the initial state as zero. goint records no types, so this
// checks the header, the variables of each state and the encoding of the values.
func ValidateGointWitness(raw []byte, maxSteps int) (int, error) {
	obj, tr, err := readWitness(raw, maxSteps, "#bigint", "#set", "#map", "#tup")
	if err != nil {
		return 0, err
	}
	source, _ := tr.Meta["source"].(string)
	description, _ := tr.Meta["format-description"].(string)
	if len(obj) != 3 || len(tr.Meta) != 5 || tr.Meta["format"] != "ITF" || tr.Meta["description"] != "Created by goint" ||
		tr.Meta["status"] != "observed" || source == "" || description == "" || len(tr.Vars) == 0 {
		return 0, errors.New("invalid goint witness header")
	}
	for i, name := range tr.Vars {
		if name == "" || slices.Contains(tr.Vars[:i], name) {
			return 0, fmt.Errorf("invalid witness variable %q", name)
		}
	}
	states, _ := obj["states"].([]any)
	for i, s := range tr.States {
		state, _ := states[i].(map[string]any)
		meta, _ := state["#meta"].(map[string]any)
		if len(meta) != 1 || meta["index"] == nil || s.Index != i || len(s.Vars) != len(tr.Vars) || len(state) != len(tr.Vars)+1 {
			return 0, fmt.Errorf("invalid witness state %d or index", i)
		}
		for _, name := range tr.Vars {
			v, ok := s.Vars[name]
			if !ok {
				return 0, fmt.Errorf("step %d: missing variable %q", i, name)
			}
			if err := checkWitnessSets(v, name); err != nil {
				return 0, fmt.Errorf("step %d: %w", i, err)
			}
		}
	}
	return len(tr.States) - 1, nil
}

// checkWitnessSets refuses a set that has an element twice. itf.Parse sorts
// sets and keeps duplicates.
func checkWitnessSets(value any, path string) error {
	items, set := []any(nil), false
	switch v := value.(type) {
	case itf.Set:
		items, set = v.Elements, true
	case itf.Tuple:
		items = v.Elements
	case itf.Variant:
		items = []any{v.Value}
	case []any:
		items = v
	case itf.Map:
		for _, e := range v.Entries {
			items = append(items, e.Key, e.Value)
		}
	case map[string]any:
		for _, e := range v {
			items = append(items, e)
		}
	}
	for i, e := range items {
		if set && i > 0 && reflect.DeepEqual(items[i-1], e) {
			return fmt.Errorf("%s: duplicate set element", path)
		}
		if err := checkWitnessSets(e, path); err != nil {
			return err
		}
	}
	return nil
}

// Check wrappers before the general ITF decoder can normalize string-keyed
// maps to records. Bound integer conversion and collection sorting work.
func checkWitnessEncoding(value any, path string, tags []string) error {
	switch v := value.(type) {
	case map[string]any:
		for key, child := range v {
			if len(key) > 4096 {
				return fmt.Errorf("%s: oversized field name", path)
			}
			if strings.HasPrefix(key, "#") && !slices.Contains(tags, key) && !(path == "state" && key == "#meta") {
				return fmt.Errorf("%s: unsupported witness tag %q", path, key)
			}
			if key == "#bigint" {
				if digits, ok := child.(string); !ok || len(digits) > 4096 {
					return fmt.Errorf("%s: invalid or oversized integer", path)
				}
			}
			if err := checkWitnessEncoding(child, path+"."+key, tags); err != nil {
				return err
			}
		}
	case []any:
		if len(v) > 65536 {
			return fmt.Errorf("%s: collection too large", path)
		}
		for i, child := range v {
			if err := checkWitnessEncoding(child, fmt.Sprintf("%s[%d]", path, i), tags); err != nil {
				return err
			}
		}
	case json.Number:
		if len(v) > 4096 {
			return fmt.Errorf("%s: oversized integer", path)
		}
	}
	return nil
}

// Parse declarations independently of values so even empty collections have
// a closed, supported element type. Record field names are simple identifiers.
type witnessType struct {
	kind   string
	elem   *witnessType
	fields map[string]*witnessType
}

func parseWitnessType(decl string) (*witnessType, error) {
	if len(decl) > 4096 {
		return nil, errors.New("type too long")
	}
	tokens := strings.Fields(strings.NewReplacer("(", " ( ", ")", " ) ", "{", " { ", "}", " } ", ":", " : ", ",", " , ").Replace(decl))
	take := func(t string) bool {
		if len(tokens) == 0 || tokens[0] != t {
			return false
		}
		tokens = tokens[1:]
		return true
	}
	var parse func(int) (*witnessType, error)
	parse = func(depth int) (*witnessType, error) {
		if depth > 16 || len(tokens) == 0 {
			return nil, errors.New("missing or deeply nested type")
		}
		t := &witnessType{kind: tokens[0]}
		tokens = tokens[1:]
		switch t.kind {
		case "Int", "Bool", "Str":
			return t, nil
		case "Seq", "Set":
			if take("(") {
				elem, err := parse(depth + 1)
				if err != nil {
					return nil, err
				}
				t.elem = elem
				if take(")") {
					return t, nil
				}
			}
		case "{":
			t.kind = "record"
			t.fields = map[string]*witnessType{}
			for len(tokens) > 0 {
				name := tokens[0]
				tokens = tokens[1:]
				if !simpleSelector.MatchString(name) || t.fields[name] != nil || !take(":") {
					return nil, fmt.Errorf("invalid or duplicate field %q", name)
				}
				field, err := parse(depth + 1)
				if err != nil {
					return nil, fmt.Errorf("field %s: %w", name, err)
				}
				t.fields[name] = field
				if take("}") {
					return t, nil
				}
				if !take(",") {
					break
				}
			}
		}
		return nil, fmt.Errorf("invalid type %q", t.kind)
	}
	t, err := parse(0)
	if err == nil && len(tokens) != 0 {
		return nil, errors.New("trailing type tokens")
	}
	return t, err
}

func (t *witnessType) check(v any, path string) error {
	switch x := v.(type) {
	case *big.Int:
		if t.kind == "Int" {
			return nil
		}
	case string:
		if t.kind == "Str" {
			return nil
		}
	case bool:
		if t.kind == "Bool" {
			return nil
		}
	case map[string]any:
		if t.kind == "record" && len(x) == len(t.fields) {
			for name, field := range t.fields {
				if err := field.check(x[name], path+"."+name); err != nil {
					return err
				}
			}
			return nil
		}
	case itf.Set:
		if t.kind == "Set" {
			// Parse sorts sets recursively without removing duplicates.
			for i, e := range x.Elements {
				if i > 0 && reflect.DeepEqual(x.Elements[i-1], e) {
					return fmt.Errorf("%s[%d]: duplicate set element", path, i)
				}
				if err := t.elem.check(e, fmt.Sprintf("%s[%d]", path, i)); err != nil {
					return err
				}
			}
			return nil
		}
	case []any:
		if t.kind == "Seq" {
			for i, e := range x {
				if err := t.elem.check(e, fmt.Sprintf("%s[%d]", path, i)); err != nil {
					return err
				}
			}
			return nil
		}
	}
	return fmt.Errorf("%s: expected %s, got %T", path, t.kind, v)
}

// Accept only Quint 0.35 literal nodes. DiffState canonicalizes sets and
// preserves multiplicity, so duplicate IR elements cannot match a valid ITF.
func decodeWitnessIR(raw any, path string) (any, error) {
	obj, _ := raw.(map[string]any)
	if obj["id"] != json.Number("0") {
		return nil, fmt.Errorf("%s: invalid IR id", path)
	}
	if len(obj) == 3 {
		switch v := obj["value"].(type) {
		case string:
			if obj["kind"] == "str" {
				return v, nil
			}
		case bool:
			if obj["kind"] == "bool" {
				return v, nil
			}
		case json.Number:
			if len(v) > 4096 {
				return nil, fmt.Errorf("%s: oversized IR integer", path)
			}
			if n, ok := new(big.Int).SetString(string(v), 10); ok && obj["kind"] == "int" && n.String() == string(v) {
				return n, nil
			}
		}
	}
	args, ok := obj["args"].([]any)
	if len(obj) != 4 || obj["kind"] != "app" || !ok {
		return nil, fmt.Errorf("%s: invalid IR literal", path)
	}
	switch obj["opcode"] {
	case "Rec":
		if len(args)%2 != 0 {
			return nil, fmt.Errorf("%s: incomplete record", path)
		}
		fields := map[string]any{}
		for i := 0; i < len(args); i += 2 {
			key, _ := args[i].(map[string]any)
			name, _ := key["value"].(string)
			if len(key) != 3 || key["kind"] != "str" || key["id"] != json.Number("0") || name == "" || len(name) > 4096 || fields[name] != nil {
				return nil, fmt.Errorf("%s: duplicate or invalid field %q", path, name)
			}
			v, err := decodeWitnessIR(args[i+1], path+"."+name)
			if err != nil {
				return nil, err
			}
			fields[name] = v
		}
		return fields, nil
	case "Set", "List":
		items := make([]any, len(args))
		for i, a := range args {
			v, err := decodeWitnessIR(a, fmt.Sprintf("%s[%d]", path, i))
			if err != nil {
				return nil, err
			}
			items[i] = v
		}
		if obj["opcode"] == "Set" {
			return itf.Set{Elements: items}, nil
		}
		return items, nil
	}
	return nil, fmt.Errorf("%s: unsupported IR opcode %v", path, obj["opcode"])
}

// A map unmarshal silently replaces repeated keys. Reject ambiguity in
// nested selectors, IR expressions and state values as well as the header.
func witnessJSON(raw []byte) (any, error) {
	if !utf8.Valid(raw) {
		return nil, errors.New("invalid UTF-8")
	}
	dec := json.NewDecoder(bytes.NewReader(raw))
	dec.UseNumber()
	budget := 1_000_000
	v, err := witnessValue(dec, 0, &budget)
	if err != nil {
		return nil, err
	}
	if _, err := dec.Token(); err != io.EOF {
		return nil, errors.New("unexpected data after witness JSON")
	}
	return v, nil
}

func witnessValue(dec *json.Decoder, depth int, budget *int) (any, error) {
	*budget--
	if depth > 128 || *budget < 0 {
		return nil, errors.New("witness JSON exceeds depth or size limit")
	}
	tok, err := dec.Token()
	if err != nil {
		return nil, err
	}
	switch tok {
	case json.Delim('{'):
		obj := make(map[string]any)
		for dec.More() {
			k, err := witnessValue(dec, depth+1, budget)
			if err != nil {
				return nil, err
			}
			key, ok := k.(string)
			if _, dup := obj[key]; !ok || dup {
				return nil, fmt.Errorf("invalid or duplicate JSON key %q", key)
			}
			obj[key], err = witnessValue(dec, depth+1, budget)
			if err != nil {
				return nil, err
			}
		}
		_, err = dec.Token()
		return obj, err
	case json.Delim('['):
		items := []any{}
		for dec.More() {
			v, err := witnessValue(dec, depth+1, budget)
			if err != nil {
				return nil, err
			}
			items = append(items, v)
		}
		_, err = dec.Token()
		return items, err
	default:
		// encoding/json replaces unpaired surrogate escapes with U+FFFD.
		// Exclude ambiguous replacement characters from this evidence format.
		if s, ok := tok.(string); ok && strings.ContainsRune(s, utf8.RuneError) {
			return nil, errors.New("ambiguous Unicode replacement character in witness JSON")
		}
		return tok, nil
	}
}
