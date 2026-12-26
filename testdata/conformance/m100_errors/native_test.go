package failures

import (
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"math"
	"os"
	"reflect"
	"strconv"
	"testing"
)

// questions is what the model of a function says about an error, in order.
type questions struct {
	vars   []error
	types  []any
	leaves int // how many of the variables and types wrap nothing that counts
	is     []error
	as     []any
}

var errorType = reflect.TypeFor[error]()

// inside returns the errors that err wraps.
func inside(err error) []error {
	switch e := err.(type) {
	case interface{ Unwrap() error }:
		return []error{e.Unwrap()}
	case interface{ Unwrap() []error }:
		return e.Unwrap()
	}
	return nil
}

func wrapsVariable(err, target error) bool {
	if e, ok := err.(interface{ Is(error) bool }); ok && e.Is(target) {
		return true
	}
	for _, e := range inside(err) {
		if errors.Is(e, target) {
			return true
		}
	}
	return false
}

// wrapsType returns the first value of the type of x that err wraps.
func wrapsType(err error, x any) (reflect.Value, bool) {
	target := reflect.New(reflect.TypeOf(x))
	if e, ok := err.(interface{ As(any) bool }); ok && e.As(target.Interface()) {
		return target.Elem(), true
	}
	for _, e := range inside(err) {
		if errors.As(e, target.Interface()) {
			return target.Elem(), true
		}
	}
	return target.Elem(), false
}

// encodeError writes an error as its record. What means nothing is under "any".
func encodeError(err error, q questions) any {
	kind := 255
	if err == nil {
		kind = 0
	}
	n := len(q.vars)
	fields := []any{}
	for i, x := range q.types {
		v, meant := reflect.Zero(reflect.TypeOf(x)), err != nil && reflect.TypeOf(err) == reflect.TypeOf(x)
		if meant {
			kind, v = n+i+1, reflect.ValueOf(err)
		}
		fields = append(fields, perhaps(encode(v, q), meant))
	}
	for i, x := range q.vars {
		if err == x {
			kind = i + 1
		}
	}
	counts := kind > q.leaves
	for _, x := range q.is {
		fields = append(fields, perhaps(encode(reflect.ValueOf(counts && wrapsVariable(err, x)), q), counts))
	}
	for _, x := range q.as {
		v, found := reflect.Zero(reflect.TypeOf(x)), false
		if counts {
			v, found = wrapsType(err, x)
		}
		fields = append(fields, perhaps(encode(reflect.ValueOf(found), q), counts), perhaps(encode(v, q), found))
	}
	return map[string]any{"fields": append([]any{map[string]any{"int": strconv.Itoa(kind)}}, fields...)}
}

func perhaps(tree any, meant bool) any {
	if meant {
		return tree
	}
	return map[string]any{"any": tree}
}

func encode(v reflect.Value, q questions) any {
	if v.Type() == errorType {
		err, _ := v.Interface().(error)
		return encodeError(err, q)
	}
	switch v.Kind() {
	case reflect.Bool:
		return map[string]any{"bool": v.Bool()}
	case reflect.Int32, reflect.Int64:
		return map[string]any{"int": strconv.FormatInt(v.Int(), 10)}
	case reflect.String:
		return map[string]any{"text": v.String()}
	case reflect.Slice:
		items := []any{}
		for i := range v.Len() {
			items = append(items, encode(v.Index(i), q))
		}
		return map[string]any{"items": items}
	case reflect.Pointer:
		if v.IsNil() {
			return map[string]any{"nil": encode(reflect.Zero(v.Type().Elem()), q)}
		}
		return map[string]any{"to": encode(v.Elem(), q)}
	case reflect.Struct:
		fields := []any{}
		for i := range v.NumField() {
			if v.Type() == reflect.TypeFor[Step]() && v.Field(i).Type() == errorType {
				continue // The model skips it.
			}
			fields = append(fields, encode(v.Field(i), q))
		}
		return map[string]any{"fields": fields}
	}
	panic(v.Kind())
}

// observe prints one compiled call.
func observe(name string, q questions, f any, args ...any) {
	fn := reflect.ValueOf(f)
	in := make([]reflect.Value, len(args))
	inputs := []any{}
	for i, a := range args {
		in[i] = reflect.New(fn.Type().In(i)).Elem()
		if a != nil {
			in[i].Set(reflect.ValueOf(a))
		}
		inputs = append(inputs, encode(in[i], q))
	}
	row := map[string]any{"name": name, "args": inputs}
	func() {
		defer func() { row["panic"] = recover() != nil }()
		outputs := []any{}
		for _, r := range fn.Call(in) {
			outputs = append(outputs, encode(r, q))
		}
		row["out"] = outputs
	}()
	data, err := json.Marshal(row)
	if err != nil {
		panic(err)
	}
	fmt.Printf("failures/%d %s\n", strconv.IntSize, data)
}

// Odd says that it is ErrGone, and that it has a Code.
type Odd struct{}

func (Odd) Error() string        { return "odd" }
func (Odd) Is(target error) bool { return target == ErrGone }
func (Odd) As(target any) bool {
	c, ok := target.(*Code)
	if ok {
		*c = 77
	}
	return ok
}

// TestNativeErrors prints compiled Go observations for the differential test in
// internal/core.
func TestNativeErrors(t *testing.T) {
	code, field, step := Code(0), (*Field)(nil), (*Step)(nil)
	_, missing := os.Open("no such file")
	list := []error{
		nil, ErrGone, ErrBusy, ErrLost, io.EOF, fs.ErrNotExist, missing, errors.New("gone"),
		Code(0), Code(-7), Code(math.MaxInt32), &Field{"name", 3}, &Field{}, field, Odd{},
		&Step{4, ErrGone}, &Step{5, nil}, &Step{6, &Step{7, ErrBusy}}, Entry{8, Code(8)}, Entry{9, ErrLost}, &Entry{10, field},
		fmt.Errorf("w: %w", ErrGone), fmt.Errorf("w: %w", ErrBusy), fmt.Errorf("w: %v", ErrGone), fmt.Errorf("w: %w", ErrLost), fmt.Errorf("w: %w", io.EOF),
		fmt.Errorf("w: %w", &Field{"deep", 1}), fmt.Errorf("w: %w", &Step{11, Code(12)}),
		fmt.Errorf("%w, %w", Code(1), Code(2)), errors.Join(ErrBusy, &Step{13, Odd{}}), errors.Join(nil, nil), errors.Join(ErrLost, &Field{"joined", 9}),
	}
	gone, both := questions{vars: []error{ErrGone}, leaves: 1, is: []error{ErrGone}}, questions{vars: []error{ErrGone}, types: []any{code}, leaves: 2, is: []error{ErrGone}, as: []any{code}}
	number := questions{types: []any{code}, leaves: 1, as: []any{code}}
	busy := questions{vars: []error{ErrBusy}, leaves: 1, is: []error{ErrBusy}}
	var tries []Try
	for i, err := range list {
		observe("Retry", questions{vars: []error{io.EOF, ErrGone}, leaves: 2, is: []error{io.EOF, ErrGone}}, Retry, err)
		observe("Same", questions{vars: []error{ErrGone}, leaves: 1}, Same, err)
		observe("Switch", questions{vars: []error{ErrLost, ErrGone}, leaves: 2}, Switch, err)
		observe("Missing", questions{vars: []error{fs.ErrNotExist}, leaves: 1, is: []error{fs.ErrNotExist}}, Missing, err)
		observe("Lost", questions{vars: []error{ErrGone, ErrLost}, leaves: 2, is: []error{ErrGone, ErrLost}}, Lost, err)
		observe("CodeOf", number, CodeOf, err)
		observe("Kept", number, Kept, err)
		observe("NameOf", questions{types: []any{field}, leaves: 1, as: []any{field}}, NameOf, err)
		observe("StepOf", questions{vars: []error{ErrBusy}, types: []any{step}, leaves: 1, is: []error{ErrBusy}, as: []any{step}}, StepOf, err)
		observe("Direct", questions{types: []any{code, step}, leaves: 1}, Direct, err)
		observe("Wrap", gone, Wrap, err)
		observe("Hide", gone, Hide, err)
		observe("Quoted", gone, Quoted, err)
		observe("Both", both, Both, err, list[(i*7+3)%len(list)])
		observe("Pass", gone, Pass, err, i%3 != 0)
		observe("Try.Failed", busy, Try.Failed, Try{int64(i), err})
		tries = append(tries, Try{int64(i), err})
		observe("Path", questions{}, Path, err, "%w")
	}
	for n := int64(-1); n < 6; n++ {
		observe("Open", questions{}, Open, n)
	}
	for _, n := range []int{0, 1, 2, 5, 8} {
		observe("Count", gone, Count, tries[:n])
		observe("First", questions{}, First, list[:n])
		observe("Sum", number, Sum, list[2*n:3*n])
	}
	observe("First", questions{}, First, []error{nil, nil, ErrGone, nil})
}

// The rejected functions see what a wrong model would miss.
func TestRejected(t *testing.T) {
	c, equal := Holds(ErrCode)
	if !Equal(3) || Equal(4) || !Matches(1) || !Late() || !Branch(true) || Branch(false) || c != 3 || !equal {
		t.Fatal("a wrong model would have been right")
	}
	if Swapped(Code(1), Code(2)) != 2 || Cause(&Step{1, ErrGone}) != ErrGone || !Joined(ErrBusy, ErrGone) {
		t.Fatal("wrong error")
	}
}
