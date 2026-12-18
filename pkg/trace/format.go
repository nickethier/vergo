package trace

import (
	"fmt"
	"math/big"
	"reflect"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"unicode"
)

// Set renders as a Quint Set(...). A Go map[string]bool stays a Quint Map.
type Set []any

// SetOf builds a Set from typed items.
func SetOf[T any](items ...T) Set {
	s := make(Set, len(items))
	for i, item := range items {
		s[i] = item
	}
	return s
}

// Tuple renders as a Quint tuple (a, b, ...). It needs at least two elements.
type Tuple []any

var (
	identRe   = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_]*$`)
	eventType = reflect.TypeFor[Event]()
	setType   = reflect.TypeFor[Set]()
	tupleType = reflect.TypeFor[Tuple]()
	bigType   = reflect.TypeFor[big.Int]()
)

// Q renders a Go value as a Quint expression.
//
// Supported: bool, string, all integer kinds (exact), *big.Int, Event, Set,
// Tuple, slices and arrays (List), maps (Map, ordered by rendered key), and
// structs (records keyed by json tag name or lowerCamelCase field name;
// unexported fields and `json:"-"` are skipped). Floats, channels, funcs,
// nil pointers and nil interfaces are errors.
//
// Quint string literals have no escape sequences, so strings containing a
// double quote, a backslash or a control character are rejected rather than
// rendered ambiguously.
func Q(v any) (string, error) {
	return render(reflect.ValueOf(v))
}

func render(v reflect.Value) (string, error) {
	if !v.IsValid() {
		return "", fmt.Errorf("trace: cannot render untyped nil")
	}
	switch v.Type() {
	case eventType:
		return renderEvent(v.Interface().(Event))
	case setType:
		return renderList(v, "Set(", ")", 0)
	case tupleType:
		return renderList(v, "(", ")", 2)
	case reflect.TypeFor[*big.Int]():
		if v.IsNil() {
			return "", fmt.Errorf("trace: cannot render nil *big.Int")
		}
		return v.Interface().(*big.Int).String(), nil
	case bigType:
		b := v.Interface().(big.Int)
		return b.String(), nil
	}
	switch v.Kind() {
	case reflect.Bool:
		return strconv.FormatBool(v.Bool()), nil
	case reflect.String:
		return renderString(v.String())
	case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:
		return strconv.FormatInt(v.Int(), 10), nil
	case reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64, reflect.Uintptr:
		return strconv.FormatUint(v.Uint(), 10), nil
	case reflect.Interface, reflect.Pointer:
		if v.IsNil() {
			return "", fmt.Errorf("trace: cannot render nil %s", v.Type())
		}
		return render(v.Elem())
	case reflect.Slice, reflect.Array:
		return renderList(v, "[", "]", 0)
	case reflect.Map:
		return renderMap(v)
	case reflect.Struct:
		return renderStruct(v)
	default:
		return "", fmt.Errorf("trace: cannot render %s as Quint", v.Type())
	}
}

func renderEvent(ev Event) (string, error) {
	if !identRe.MatchString(ev.Tag) {
		return "", fmt.Errorf("trace: invalid event tag %q", ev.Tag)
	}
	if ev.Value == nil {
		return ev.Tag, nil
	}
	val, err := Q(ev.Value)
	if err != nil {
		return "", fmt.Errorf("event %s: %w", ev.Tag, err)
	}
	return ev.Tag + "(" + val + ")", nil
}

func renderString(s string) (string, error) {
	for _, r := range s {
		if r == '"' || r == '\\' || unicode.IsControl(r) {
			return "", fmt.Errorf("trace: string %q is not representable as a Quint literal", s)
		}
	}
	return `"` + s + `"`, nil
}

func renderList(v reflect.Value, open, close string, minLen int) (string, error) {
	if v.Len() < minLen {
		return "", fmt.Errorf("trace: %s needs at least %d elements, got %d", v.Type(), minLen, v.Len())
	}
	parts := make([]string, v.Len())
	for i := range parts {
		p, err := render(v.Index(i))
		if err != nil {
			return "", fmt.Errorf("index %d: %w", i, err)
		}
		parts[i] = p
	}
	return open + strings.Join(parts, ", ") + close, nil
}

func renderMap(v reflect.Value) (string, error) {
	type entry struct{ key, text string }
	entries := make([]entry, 0, v.Len())
	for it := v.MapRange(); it.Next(); {
		k, err := render(it.Key())
		if err != nil {
			return "", fmt.Errorf("map key: %w", err)
		}
		val, err := render(it.Value())
		if err != nil {
			return "", fmt.Errorf("map value for %s: %w", k, err)
		}
		entries = append(entries, entry{k, k + " -> " + val})
	}
	slices.SortFunc(entries, func(a, b entry) int { return strings.Compare(a.key, b.key) })
	parts := make([]string, len(entries))
	for i, e := range entries {
		parts[i] = e.text
	}
	return "Map(" + strings.Join(parts, ", ") + ")", nil
}

func renderStruct(v reflect.Value) (string, error) {
	t := v.Type()
	var parts []string
	for i := range t.NumField() {
		f := t.Field(i)
		if !f.IsExported() {
			continue
		}
		name := fieldName(f)
		if name == "" {
			continue
		}
		if !identRe.MatchString(name) {
			return "", fmt.Errorf("trace: invalid record field name %q on %s", name, t)
		}
		val, err := render(v.Field(i))
		if err != nil {
			return "", fmt.Errorf("field %s: %w", name, err)
		}
		parts = append(parts, name+": "+val)
	}
	if len(parts) == 0 {
		return "", fmt.Errorf("trace: struct %s has no exported fields to render", t)
	}
	return "{ " + strings.Join(parts, ", ") + " }", nil
}

// fieldName returns the Quint record field for f, or "" to skip it.
func fieldName(f reflect.StructField) string {
	if tag, ok := f.Tag.Lookup("json"); ok {
		name, _, _ := strings.Cut(tag, ",")
		if name == "-" && !strings.Contains(tag, ",") {
			return ""
		}
		if name != "" {
			return name
		}
	}
	r := []rune(f.Name)
	// Lower the leading run of capitals so IDs becomes ids and HTTPCode httpCode.
	n := 0
	for n < len(r) && unicode.IsUpper(r[n]) {
		n++
	}
	if n > 1 && n < len(r) {
		n--
	}
	for i := range n {
		r[i] = unicode.ToLower(r[i])
	}
	return string(r)
}
