package quint

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math/big"
	"strings"
	"unicode/utf8"

	"github.com/nickethier/vergo/pkg/itf"
)

// ValidateWitnessITF checks a Quint 0.35 Apalache observation witness and
// returns its final step, counting the initial state as zero. Support only
// nonempty, scalar Int, Bool and Str state vectors. During generation compare
// every value to the same invocation's Quint IR trace. Offline callers may
// omit trace only when independently checking the persisted byte digest.
func ValidateWitnessITF(rawITF []byte, trace json.RawMessage, maxSteps int) (int, error) {
	doc, err := witnessJSON(rawITF)
	if err != nil {
		return 0, fmt.Errorf("witness ITF: %w", err)
	}
	tr, err := itf.Parse(rawITF)
	if err != nil {
		return 0, err
	}
	step := len(tr.States) - 1
	obj, _ := doc.(map[string]any)
	states, _ := obj["states"].([]any)
	types, _ := tr.Meta["varTypes"].(map[string]any)
	if len(obj) != 3 || tr.Meta["format"] != "ITF" || len(tr.Vars) == 0 || len(types) != len(tr.Vars) ||
		len(states) != len(tr.States) || step < 0 || step > maxSteps {
		return 0, errors.New("invalid Apalache witness header or length")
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
	seen := make(map[string]bool)
	for _, name := range tr.Vars {
		if name == "" || seen[name] || types[name] == nil {
			return 0, fmt.Errorf("invalid witness variable %q", name)
		}
		seen[name] = true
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
			if !witnessScalar(types[name], s.Vars[name]) {
				return 0, fmt.Errorf("missing or unsupported witness variable %q at step %d", name, i)
			}
		}
		if trace != nil && !sameWitnessRecord(records[i], s.Vars) {
			return 0, fmt.Errorf("witness IR does not match ITF at step %d", i)
		}
	}
	return step, nil
}

func witnessScalar(typ, value any) bool {
	switch value.(type) {
	case *big.Int:
		return typ == "Int"
	case bool:
		return typ == "Bool"
	case string:
		return typ == "Str"
	}
	return false
}

// Quint represents a state as Rec(name, value, ...). The field order is
// immaterial. Reject duplicate names even when their values agree.
func sameWitnessRecord(record any, vars map[string]any) bool {
	obj, _ := record.(map[string]any)
	args, _ := obj["args"].([]any)
	if len(obj) != 4 || obj["id"] != json.Number("0") || obj["kind"] != "app" || obj["opcode"] != "Rec" || len(args) != 2*len(vars) {
		return false
	}
	seen := make(map[string]bool)
	for i := 0; i < len(args); i += 2 {
		key, _ := args[i].(map[string]any)
		val, _ := args[i+1].(map[string]any)
		name, _ := key["value"].(string)
		if len(key) != 3 || key["id"] != json.Number("0") || key["kind"] != "str" || seen[name] ||
			len(val) != 3 || val["id"] != json.Number("0") {
			return false
		}
		seen[name] = true
		var kind string
		want := vars[name]
		switch v := want.(type) {
		case *big.Int:
			kind, want = "int", json.Number(v.String())
		case string:
			kind = "str"
		case bool:
			kind = "bool"
		default:
			return false
		}
		if val["kind"] != kind || val["value"] != want {
			return false
		}
	}
	return true
}

// A map unmarshal silently replaces repeated keys. Reject ambiguity in
// nested selectors, IR expressions and state values as well as the header.
func witnessJSON(raw []byte) (any, error) {
	if !utf8.Valid(raw) {
		return nil, errors.New("invalid UTF-8")
	}
	dec := json.NewDecoder(bytes.NewReader(raw))
	dec.UseNumber()
	v, err := witnessValue(dec)
	if err != nil {
		return nil, err
	}
	if _, err := dec.Token(); err != io.EOF {
		return nil, errors.New("unexpected data after witness JSON")
	}
	return v, nil
}

func witnessValue(dec *json.Decoder) (any, error) {
	tok, err := dec.Token()
	if err != nil {
		return nil, err
	}
	switch tok {
	case json.Delim('{'):
		obj := make(map[string]any)
		for dec.More() {
			k, err := witnessValue(dec)
			if err != nil {
				return nil, err
			}
			key, ok := k.(string)
			if _, dup := obj[key]; !ok || dup {
				return nil, fmt.Errorf("invalid or duplicate JSON key %q", key)
			}
			obj[key], err = witnessValue(dec)
			if err != nil {
				return nil, err
			}
		}
		_, err = dec.Token()
		return obj, err
	case json.Delim('['):
		items := []any{}
		for dec.More() {
			v, err := witnessValue(dec)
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
