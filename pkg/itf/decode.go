package itf

import (
	"fmt"
	"math/big"
	"reflect"
	"strings"
)

// DecodePicks binds all active picks to a struct. Every exported field is
// required, and every active pick must be consumed. Fields use lowerCamelCase
// or a quint tag such as `quint:"mid"`. Use struct{} for actions without picks.
// DecodePicks returns the zero value on error.
func DecodePicks[T any](p Picks) (T, error) {
	var zero T
	if reflect.TypeFor[T]().Kind() != reflect.Struct {
		return zero, fmt.Errorf("expected struct for picks, got %s", reflect.TypeFor[T]())
	}
	return decode[T](p.values, "picks")
}

// Decode converts a parsed ITF value, for example a Variant.Value, to T.
// Integers require an exact fit or big.Int / *big.Int. Lists bind to slices,
// tuples to arrays, and records to structs. A field tagged `quint:"ids,set"`
// binds a set to a slice in canonical order. String-keyed maps and records
// share the same representation. Map, Variant, Set and Tuple retain their
// ITF shape for heterogeneous payloads.
func Decode[T any](value any) (T, error) {
	return decode[T](value, "value")
}

func decode[T any](src any, path string) (T, error) {
	var out T
	if err := assign(reflect.ValueOf(&out).Elem(), src, path); err != nil {
		var zero T
		return zero, err
	}
	return out, nil
}

func assign(dst reflect.Value, src any, path string) error {
	mismatch := func() error {
		return fmt.Errorf("%s: expected %s, got %s", path, dst.Type(), formatValue(src))
	}
	switch dst.Interface().(type) {
	case Set, Map, Tuple, Variant:
		// Copy the payload: a handler may mutate its inputs but cannot
		// change the original trace later used to evaluate coverage.
		if reflect.TypeOf(src) != dst.Type() {
			return mismatch()
		}
		v, err := Canonicalize(src)
		if err != nil {
			return fmt.Errorf("%s: %w", path, err)
		}
		if reflect.TypeOf(v) != dst.Type() {
			return mismatch()
		}
		dst.Set(reflect.ValueOf(v))
		return nil
	case big.Int, *big.Int:
		n, ok := src.(*big.Int)
		if !ok || n == nil {
			return mismatch()
		}
		value := reflect.ValueOf(new(big.Int).Set(n))
		if dst.Kind() != reflect.Pointer {
			value = value.Elem()
		}
		dst.Set(value)
		return nil
	}

	switch dst.Kind() {
	case reflect.Bool:
		v, ok := src.(bool)
		if !ok {
			return mismatch()
		}
		dst.SetBool(v)
	case reflect.String:
		v, ok := src.(string)
		if !ok {
			return mismatch()
		}
		dst.SetString(v)
	case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:
		n, ok := src.(*big.Int)
		if !ok || n == nil {
			return mismatch()
		}
		if !n.IsInt64() || dst.OverflowInt(n.Int64()) {
			return fmt.Errorf("%s: %s overflows %s", path, n, dst.Type())
		}
		dst.SetInt(n.Int64())
	case reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64, reflect.Uintptr:
		n, ok := src.(*big.Int)
		if !ok || n == nil {
			return mismatch()
		}
		if !n.IsUint64() || dst.OverflowUint(n.Uint64()) {
			return fmt.Errorf("%s: %s overflows %s", path, n, dst.Type())
		}
		dst.SetUint(n.Uint64())
	case reflect.Struct:
		fields, ok := src.(map[string]any)
		if !ok {
			return mismatch()
		}
		return assignRecord(dst, fields, path)
	case reflect.Slice:
		list, ok := src.([]any)
		if !ok {
			return mismatch()
		}
		dst.Set(reflect.MakeSlice(dst.Type(), len(list), len(list)))
		return assignElements(dst, list, path)
	case reflect.Array:
		t, ok := src.(Tuple)
		if !ok || len(t.Elements) != dst.Len() {
			return mismatch()
		}
		return assignElements(dst, t.Elements, path)
	case reflect.Map:
		var entries []MapEntry
		switch m := src.(type) {
		case Map:
			entries = m.Entries
		case map[string]any:
			for _, k := range sortedKeys(m) {
				entries = append(entries, MapEntry{k, m[k]})
			}
		default:
			return mismatch()
		}
		dst.Set(reflect.MakeMapWithSize(dst.Type(), len(entries)))
		for _, entry := range entries {
			k, v := reflect.New(dst.Type().Key()).Elem(), reflect.New(dst.Type().Elem()).Elem()
			entryPath := keyPath(path, formatValue(entry.Key))
			if err := assign(k, entry.Key, entryPath); err != nil {
				return err
			}
			if err := assign(v, entry.Value, entryPath); err != nil {
				return err
			}
			dst.SetMapIndex(k, v)
		}
	default:
		return fmt.Errorf("%s: unsupported destination type %s", path, dst.Type())
	}
	return nil
}

func assignElements(dst reflect.Value, list []any, path string) error {
	for i, v := range list {
		if err := assign(dst.Index(i), v, fmt.Sprintf("%s[%d]", path, i)); err != nil {
			return err
		}
	}
	return nil
}

func assignRecord(dst reflect.Value, fields map[string]any, path string) error {
	seen := make(map[string]bool, dst.NumField())
	for i := 0; i < dst.NumField(); i++ {
		f := dst.Type().Field(i)
		if !f.IsExported() {
			continue
		}
		name, option, _ := strings.Cut(f.Tag.Get("quint"), ",")
		if name == "" {
			name = lowerCamel(f.Name)
		}
		if seen[name] {
			return fmt.Errorf("%s: duplicate field %q", path, name)
		}
		seen[name] = true
		value, ok := fields[name]
		if !ok {
			return fmt.Errorf("%s: missing field %q", path, name)
		}
		p := fieldPath(path, name)
		switch option {
		case "":
		case "set":
			set, ok := value.(Set)
			if !ok || f.Type.Kind() != reflect.Slice {
				return fmt.Errorf("%s: set tag requires an ITF set and a slice field", p)
			}
			value = set.Elements
		default:
			return fmt.Errorf("%s: unsupported quint option %q", p, option)
		}
		if err := assign(dst.Field(i), value, p); err != nil {
			return err
		}
	}
	for _, name := range sortedKeys(fields) {
		if !seen[name] {
			return fmt.Errorf("%s: unexpected field %q", path, name)
		}
	}
	return nil
}
