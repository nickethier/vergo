package itf

import (
	"encoding/json"
	"fmt"
	"maps"
	"math/big"
	"reflect"
	"sort"
	"strconv"
	"strings"
	"unicode"
)

type FieldDiff struct {
	Path string
	Kind string
	Want string
	Got  string
}

func (d FieldDiff) String() string {
	switch d.Kind {
	case "missing":
		return fmt.Sprintf("%s: missing (want %s)", d.Path, d.Want)
	case "unexpected":
		return fmt.Sprintf("%s: unexpected (got %s)", d.Path, d.Got)
	default:
		return fmt.Sprintf("%s: want %s, got %s", d.Path, d.Want, d.Got)
	}
}

// SetOf makes a set for a snapshot. A plain slice is an ordered list.
func SetOf[T any](elements ...T) Set {
	s := Set{Elements: make([]any, len(elements))}
	for i, e := range elements {
		s.Elements[i] = e
	}
	return s
}

func FormatDiffs(diffs []FieldDiff) string {
	lines := make([]string, len(diffs))
	for i, d := range diffs {
		lines[i] = d.String()
	}
	return strings.Join(lines, "\n")
}

// Canonicalize converts a Go snapshot into ITF values. Exported struct fields
// use their explicit JSON names or lowerCamelCase by default. Zero values
// are included even with omitempty; fields tagged json:"-" are excluded.
func Canonicalize(v any) (any, error) { return canonical(reflect.ValueOf(v), 0) }

func canonical(v reflect.Value, depth int) (any, error) {
	return canonicalFields(v, depth, nil)
}

// Only the outer record is projected. Nested values are compared in full.
func canonicalFields(v reflect.Value, depth int, fields map[string]bool) (any, error) {
	// Bound recursion for cyclic snapshots as well as deeply nested inputs.
	if depth > 1000 {
		return nil, fmt.Errorf("snapshot exceeds maximum nesting depth (possibly cyclic)")
	}
	if v.IsValid() && (v.Kind() == reflect.Interface || v.Kind() == reflect.Pointer) {
		if v.IsNil() {
			return nil, nil
		}
		if n, ok := v.Interface().(*big.Int); ok {
			return new(big.Int).Set(n), nil
		}
		return canonicalFields(v.Elem(), depth+1, fields)
	}
	if !v.IsValid() {
		return nil, nil
	}
	convert := func(value any) (any, error) { return canonical(reflect.ValueOf(value), depth+1) }
	switch x := v.Interface().(type) {
	case big.Int:
		return new(big.Int).Set(&x), nil
	case json.Number:
		return parseInteger(x.String())
	case Variant:
		value, err := convert(x.Value)
		return Variant{x.Tag, value}, err
	case Set:
		elements, err := canonicalElements(reflect.ValueOf(x.Elements), depth)
		if err != nil {
			return nil, err
		}
		return sortedSet(elements), nil
	case Tuple:
		elements, err := canonicalElements(reflect.ValueOf(x.Elements), depth)
		return Tuple{elements}, err
	case Map:
		entries := make([]MapEntry, 0, len(x.Entries))
		for i, entry := range x.Entries {
			key, err := convert(entry.Key)
			if err != nil {
				return nil, fmt.Errorf("entry %d key: %w", i, err)
			}
			if k, ok := key.(string); ok && fields != nil && !fields[k] {
				continue
			}
			value, err := convert(entry.Value)
			if err != nil {
				return nil, fmt.Errorf("entry %d value: %w", i, err)
			}
			entries = append(entries, MapEntry{key, value})
		}
		return normalizeMap(entries)
	}
	switch v.Kind() {
	case reflect.Bool:
		return v.Bool(), nil
	case reflect.String:
		return v.String(), nil
	case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:
		return big.NewInt(v.Int()), nil
	case reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64, reflect.Uintptr:
		return new(big.Int).SetUint64(v.Uint()), nil
	case reflect.Slice, reflect.Array:
		return canonicalElements(v, depth)
	case reflect.Map:
		if v.Type().Key().Kind() == reflect.String {
			obj := make(map[string]any, v.Len())
			keys := v.MapKeys()
			sort.Slice(keys, func(i, j int) bool { return keys[i].String() < keys[j].String() })
			for _, key := range keys {
				if fields != nil && !fields[key.String()] {
					continue
				}
				value, err := canonical(v.MapIndex(key), depth+1)
				if err != nil {
					return nil, fmt.Errorf("key %q: %w", key.String(), err)
				}
				obj[key.String()] = value
			}
			return obj, nil
		}
		entries := make([]MapEntry, 0, v.Len())
		iter := v.MapRange()
		for iter.Next() {
			key, err := canonical(iter.Key(), depth+1)
			if err != nil {
				return nil, fmt.Errorf("map key: %w", err)
			}
			value, err := canonical(iter.Value(), depth+1)
			if err != nil {
				return nil, fmt.Errorf("map key %s: %w", formatValue(key), err)
			}
			entries = append(entries, MapEntry{key, value})
		}
		return normalizeMap(entries)
	case reflect.Struct:
		obj := make(map[string]any)
		for i := 0; i < v.NumField(); i++ {
			field := v.Type().Field(i)
			if !field.IsExported() {
				continue
			}
			tag := field.Tag.Get("json")
			if tag == "-" {
				continue
			}
			name, _, _ := strings.Cut(tag, ",")
			if name == "" {
				name = lowerCamel(field.Name)
			}
			if fields != nil && !fields[name] {
				continue
			}
			if _, exists := obj[name]; exists {
				return nil, fmt.Errorf("duplicate snapshot field %q", name)
			}
			value, err := canonical(v.Field(i), depth+1)
			if err != nil {
				return nil, fmt.Errorf("field %s: %w", name, err)
			}
			obj[name] = value
		}
		return obj, nil
	default:
		return nil, fmt.Errorf("unsupported snapshot type %s", v.Type())
	}
}

func canonicalElements(v reflect.Value, depth int) ([]any, error) {
	elements := make([]any, v.Len())
	for i := range elements {
		value, err := canonical(v.Index(i), depth+1)
		if err != nil {
			return nil, fmt.Errorf("element %d: %w", i, err)
		}
		elements[i] = value
	}
	return elements, nil
}

func lowerCamel(name string) string {
	letters := []rune(name)
	for i, c := range letters {
		if !unicode.IsUpper(c) || (i > 0 && i+1 < len(letters) && unicode.IsLower(letters[i+1])) {
			break
		}
		letters[i] = unicode.ToLower(c)
	}
	return string(letters)
}

func sortedSet(elements []any) Set {
	if len(elements) < 2 {
		return Set{elements}
	}
	// Format each element once, because formatting takes longer than sorting.
	type keyed struct {
		key   string
		value any
	}
	list := make([]keyed, len(elements))
	for i, e := range elements {
		list[i] = keyed{formatValue(e), e}
	}
	sort.Slice(list, func(i, j int) bool { return list[i].key < list[j].key })
	for i := range list {
		elements[i] = list[i].value
	}
	return Set{elements}
}

func normalizeMap(entries []MapEntry) (any, error) {
	obj := make(map[string]any, len(entries))
	for _, entry := range entries {
		key, ok := entry.Key.(string)
		if !ok {
			sort.Slice(entries, func(i, j int) bool { return formatValue(entries[i].Key) < formatValue(entries[j].Key) })
			for i := 1; i < len(entries); i++ {
				key := formatValue(entries[i].Key)
				if formatValue(entries[i-1].Key) == key {
					return nil, fmt.Errorf("duplicate map key %s", key)
				}
			}
			return Map{entries}, nil
		}
		if _, exists := obj[key]; exists {
			return nil, fmt.Errorf("duplicate map key %q", key)
		}
		obj[key] = entry.Value
	}
	return obj, nil
}

// formatValue is a type-preserving ordering key for canonical values, and the
// input of ExecutionSHA256. Format is the text for people. Collection prefixes distinguish equal-looking elements.
func formatValue(v any) string {
	var b strings.Builder
	appendValue(&b, v)
	return b.String()
}

func appendValue(b *strings.Builder, v any) {
	switch x := v.(type) {
	case nil:
		b.WriteString("null")
	case bool:
		b.WriteString(strconv.FormatBool(x))
	case string:
		b.WriteString(strconv.Quote(x))
	case *big.Int:
		b.WriteString(x.String())
	case []any:
		appendElements(b, x)
	case Set:
		b.WriteString("set")
		appendElements(b, x.Elements)
	case Tuple:
		b.WriteString("tuple")
		appendElements(b, x.Elements)
	case Variant:
		b.WriteString("variant(")
		b.WriteString(strconv.Quote(x.Tag))
		b.WriteString(", ")
		appendValue(b, x.Value)
		b.WriteByte(')')
	case map[string]any:
		b.WriteByte('{')
		for i, k := range sortedKeys(x) {
			if i > 0 {
				b.WriteString(", ")
			}
			b.WriteString(strconv.Quote(k))
			b.WriteString(": ")
			appendValue(b, x[k])
		}
		b.WriteByte('}')
	case Map:
		b.WriteString("map{")
		for i, entry := range x.Entries {
			if i > 0 {
				b.WriteString(", ")
			}
			appendValue(b, entry.Key)
			b.WriteString(": ")
			appendValue(b, entry.Value)
		}
		b.WriteByte('}')
	default:
		fmt.Fprintf(b, "<%T>", v)
	}
}

func appendElements(b *strings.Builder, values []any) {
	b.WriteByte('[')
	for i, value := range values {
		if i > 0 {
			b.WriteString(", ")
		}
		appendValue(b, value)
	}
	b.WriteByte(']')
}

// Var looks up a variable by its name in the model. A trace of a module
// instance qualifies names, as in main::instance::x. The last part is enough
// when it is unambiguous.
func (s State) Var(name string) (any, bool) { return lookupVar(s.Vars, name) }

func lookupVar(vars map[string]any, name string) (any, bool) {
	if v, ok := vars[name]; ok {
		return v, true
	}
	full, ok := shortVars(vars)[name]
	return vars[full], ok
}

// shortVars maps the last part of each qualified name to the whole name. It
// leaves out parts that several variables share.
func shortVars(vars map[string]any) map[string]string {
	short := make(map[string]string)
	for _, full := range sortedKeys(vars) {
		i := strings.LastIndex(full, "::")
		if i < 0 {
			continue
		}
		name := full[i+2:]
		if _, shared := short[name]; shared {
			short[name] = ""
			continue
		}
		short[name] = full
	}
	for name, full := range short {
		if _, taken := vars[name]; taken || full == "" {
			delete(short, name)
		}
	}
	return short
}

// DiffState compares decoded model variables (want) with a Go snapshot (got).
// Observe selects top-level names; an empty selection compares all fields.
// Names can leave out the module path as in State.Var.
func DiffState(modelVars map[string]any, snapshot any, observe []string) ([]FieldDiff, error) {
	want := modelVars
	var fields map[string]bool
	if len(observe) > 0 {
		fields = make(map[string]bool, len(observe))
		want = make(map[string]any, len(observe))
		for _, name := range observe {
			v, ok := lookupVar(modelVars, name)
			if !ok {
				return nil, fmt.Errorf("observed variable %q is missing from model state", name)
			}
			fields[name], want[name] = true, v
		}
	}
	value, err := canonicalFields(reflect.ValueOf(snapshot), 0, fields)
	if err != nil {
		return nil, err
	}
	got, ok := value.(map[string]any)
	if !ok {
		return nil, fmt.Errorf("snapshot must canonicalize to a string-keyed map, got %T", value)
	}
	if short := shortVars(modelVars); len(observe) == 0 && len(short) > 0 {
		want = maps.Clone(modelVars)
		for name, full := range short {
			if _, exact := got[full]; !exact {
				want[name] = want[full]
				delete(want, full)
			}
		}
	}
	var diffs []FieldDiff
	diffMap(&diffs, "", want, got, fieldPath)
	sort.SliceStable(diffs, func(i, j int) bool { return diffs[i].Path < diffs[j].Path })
	return diffs, nil
}

func fieldPath(path, key string) string {
	if !plainKey(key) {
		return path + "[" + strconv.Quote(key) + "]"
	}
	if path == "" {
		return key
	}
	return path + "." + key
}

func diffMap(diffs *[]FieldDiff, path string, want, got map[string]any, child func(string, string) string) {
	for k, v := range want {
		p := child(path, k)
		if g, ok := got[k]; ok {
			diffValue(diffs, p, v, g)
		} else {
			*diffs = append(*diffs, FieldDiff{Path: p, Kind: "missing", Want: Format(v)})
		}
	}
	for k, v := range got {
		if _, ok := want[k]; !ok {
			*diffs = append(*diffs, FieldDiff{Path: child(path, k), Kind: "unexpected", Got: Format(v)})
		}
	}
}

func diffValue(diffs *[]FieldDiff, path string, want, got any) {
	switch w := want.(type) {
	case map[string]any:
		if g, ok := got.(map[string]any); ok {
			diffMap(diffs, path, w, g, fieldPath)
			return
		}
	case Map:
		if g, ok := got.(Map); ok {
			diffMap(diffs, path, entryValues(w), entryValues(g), keyPath)
			return
		}
	case Variant:
		if g, ok := got.(Variant); ok && w.Tag == g.Tag {
			diffValue(diffs, path+".value", w.Value, g.Value)
			return
		}
	case Set:
		if g, ok := got.(Set); ok {
			diffSet(diffs, path, w, g)
			return
		}
	case Tuple:
		if g, ok := got.(Tuple); ok {
			diffSequence(diffs, path, w.Elements, g.Elements)
			return
		}
	case []any:
		if g, ok := got.([]any); ok {
			diffSequence(diffs, path, w, g)
			return
		}
	}
	w, g := formatValue(want), formatValue(got)
	if w != g {
		*diffs = append(*diffs, FieldDiff{path, "mismatch", Format(want), Format(got)})
	}
}

// Report the differing elements only. Preserve multiplicity so an accidental
// duplicate in a Go snapshot cannot silently disappear during comparison.
func diffSet(diffs *[]FieldDiff, path string, want, got Set) {
	count := make(map[string]int)
	text := make(map[string]string)
	for _, element := range want.Elements {
		key := formatValue(element)
		count[key]++
		text[key] = Format(element)
	}
	for _, element := range got.Elements {
		key := formatValue(element)
		count[key]--
		text[key] = Format(element)
	}
	for _, key := range sortedKeys(count) {
		for range count[key] {
			*diffs = append(*diffs, FieldDiff{path, "missing", text[key], ""})
		}
		for range -count[key] {
			*diffs = append(*diffs, FieldDiff{path, "unexpected", "", text[key]})
		}
	}
}

func entryValues(m Map) map[string]any {
	values := make(map[string]any, len(m.Entries))
	for _, entry := range m.Entries {
		values[formatValue(entry.Key)] = entry.Value
	}
	return values
}

func keyPath(path, key string) string { return path + "[" + key + "]" }

func diffSequence(diffs *[]FieldDiff, path string, want, got []any) {
	for i := 0; i < max(len(want), len(got)); i++ {
		p := keyPath(path, strconv.Itoa(i))
		switch {
		case i >= len(want):
			*diffs = append(*diffs, FieldDiff{Path: p, Kind: "unexpected", Got: Format(got[i])})
		case i >= len(got):
			*diffs = append(*diffs, FieldDiff{Path: p, Kind: "missing", Want: Format(want[i])})
		default:
			diffValue(diffs, p, want[i], got[i])
		}
	}
}
