package variants

import (
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"reflect"
	"strconv"
	"strings"
	"testing"
)

// kinds lists the types that the model of a function has for an interface, in
// order. A nil entry means that the interface type has no model.
type kinds map[reflect.Type][]any

var (
	anyType   = reflect.TypeFor[any]()
	bodyType  = reflect.TypeFor[Body]()
	shapeType = reflect.TypeFor[Shape]()
	exprType  = reflect.TypeFor[Expr]()
)

// encode writes a value as the model sees it. An interface is its Kind and a
// value for each listed type, of which only one means something.
func encode(v reflect.Value, known kinds) any {
	switch v.Kind() {
	case reflect.Interface:
		list, ok := known[v.Type()]
		if !ok {
			return nil
		}
		kind, alts := 255, []any{}
		if v.IsNil() {
			kind = 0
		}
		for i, x := range list {
			alt := reflect.Zero(reflect.TypeOf(x))
			if !v.IsNil() && v.Elem().Type() == alt.Type() {
				kind, alt = i+1, v.Elem()
			}
			alts = append(alts, encode(alt, known))
		}
		return map[string]any{"kind": kind, "alts": alts}
	case reflect.Bool:
		return map[string]any{"bool": v.Bool()}
	case reflect.Int, reflect.Int32, reflect.Int64:
		return map[string]any{"int": strconv.FormatInt(v.Int(), 10)}
	case reflect.Uint8:
		return map[string]any{"int": strconv.FormatUint(v.Uint(), 10)}
	case reflect.String:
		return map[string]any{"text": v.String()}
	case reflect.Slice:
		switch v.Type().Elem().Kind() {
		case reflect.Struct, reflect.Interface:
			items := []any{}
			for i := range v.Len() {
				items = append(items, encode(v.Index(i), known))
			}
			return map[string]any{"items": items}
		}
		out := []string{}
		for i := range v.Len() {
			out = append(out, strconv.FormatInt(v.Index(i).Int(), 10))
		}
		return map[string]any{"list": out}
	case reflect.Pointer:
		if v.IsNil() {
			return map[string]any{"nil": encode(reflect.Zero(v.Type().Elem()), known)}
		}
		return map[string]any{"to": encode(v.Elem(), known)}
	case reflect.Struct:
		fields := []any{}
		for i := range v.NumField() {
			if v.Type() == reflect.TypeFor[Add]() && v.Field(i).Type() == exprType {
				continue // The model skips it.
			}
			fields = append(fields, encode(v.Field(i), known))
		}
		return map[string]any{"fields": fields}
	}
	panic(v.Kind())
}

// observe prints one compiled call.
func observe(name string, known kinds, f any, args ...any) {
	row := map[string]any{"name": name}
	fn := reflect.ValueOf(f)
	in := make([]reflect.Value, len(args))
	inputs := []any{}
	for i, a := range args {
		in[i] = reflect.New(fn.Type().In(i)).Elem()
		if a != nil {
			in[i].Set(reflect.ValueOf(a))
		}
		inputs = append(inputs, encode(in[i], known))
	}
	row["args"] = inputs
	func() {
		defer func() { row["panic"] = recover() != nil }()
		outputs := []any{}
		for _, r := range fn.Call(in) {
			outputs = append(outputs, encode(r, known))
		}
		row["out"] = outputs
	}()
	data, err := json.Marshal(row)
	if err != nil {
		panic(err)
	}
	fmt.Printf("variants/%d %s\n", strconv.IntSize, data)
}

// Foreign implements Body and Shape, but no function here looks for it.
type Foreign struct{ Empty }

func (Foreign) Area() int64 { return 1 }

// Mine has the same layout as a listed type.
type Mine string

// TestNativeInterfaces prints compiled Go observations for the differential test
// in internal/core.
func TestNativeInterfaces(t *testing.T) {
	text, number := &Text{"é job"}, &Number{math.MinInt64, "low"}
	var noText *Text
	var noNumber *Number
	values := []any{
		nil, int32(-5), int64(math.MinInt64), int64(7), 7, uint8(200), "", "text", Mine("text"), true, 1.5,
		[]int32{1, -2, 3}, []int32(nil), []int64{4}, Text{"ab"}, Text{}, text, noText, Empty{}, errors.New("x"),
	}
	for _, v := range values {
		observe("Class", kinds{anyType: {int32(0), ""}}, Class, v)
		observe("Size", kinds{anyType: {"", []int32{}, Text{}, noText, int64(0), uint8(0)}}, Size, v)
		observe("First", kinds{anyType: {noText}}, First, v)
		observe("Must", kinds{anyType: {int64(0)}}, Must, v)
		observe("Or", kinds{anyType: {int64(0)}}, Or, v, int64(-3))
	}
	observe("Classes", nil, Classes, int32(4), "a", true)
	observe("Classes", nil, Classes, int32(math.MinInt32), "", false)

	bodies := []any{nil, text, noText, &Text{}, number, noNumber, &Number{N: 3}, Empty{}, Foreign{}, &Foreign{}, &Empty{}}
	body := func(x any) Body {
		if x == nil {
			return nil
		}
		return x.(Body)
	}
	var all []Body
	var list []Message
	for i, x := range bodies {
		m := Message{int64(i) - 2, body(x)}
		all, list = append(all, m.Body), append(list, m)
		observe("Cost", kinds{bodyType: {noText, noNumber, Empty{}}}, Cost, m)
		observe("Message.GetBody", kinds{bodyType: {}}, (*Message).GetBody, &m)
		observe("Message.GetText", kinds{bodyType: {noText}}, (*Message).GetText, &m)
		observe("Message.GetNumber", kinds{bodyType: {noNumber}}, (*Message).GetNumber, &m)
	}
	observe("Message.GetBody", kinds{bodyType: {}}, (*Message).GetBody, (*Message)(nil))
	observe("Message.GetText", kinds{bodyType: {noText}}, (*Message).GetText, (*Message)(nil))
	observe("Message.GetNumber", kinds{bodyType: {noNumber}}, (*Message).GetNumber, (*Message)(nil))
	for _, n := range []int{0, 1, 2, 5, 8} {
		observe("Texts", kinds{bodyType: {noText}}, Texts, list[:n])
		observe("Last", kinds{bodyType: {}}, Last, all[:n])
	}
	for _, s := range []string{"", "note"} {
		observe("NewText", kinds{bodyType: {noText}}, NewText, int64(len(s)), s)
	}
	for _, n := range []int64{math.MinInt64, -1, 0, 1, math.MaxInt64} {
		observe("Pick", kinds{bodyType: {noNumber, Empty{}}}, Pick, n)
		observe("Picked", nil, Picked, n)
		observe("Known", nil, Known, n)
	}
	observe("NilCall", nil, NilCall)
	for _, s := range []any{nil, Square{4}, Square{math.MaxInt64}, &Square{4}, &Rect{2, 3}, (*Rect)(nil), Foreign{}} {
		observe("Area", kinds{shapeType: {Square{}, (*Rect)(nil)}}, Area, s)
	}
	for _, e := range []any{nil, Lit{9}, Add{Op: "+", L: Lit{1}}, Add{Op: "-"}, &Lit{9}} {
		observe("Literal", kinds{exprType: {Lit{}, Add{}}}, Literal, e)
	}
	reader := kinds{reflect.TypeOf(Block{}).Field(0).Type: {}}
	for _, r := range []any{nil, strings.NewReader("x"), (*strings.Reader)(nil)} {
		observe("NewBlock", reader, NewBlock, r)
	}
	observe("Block.Ready", reader, (*Block).Ready, (*Block)(nil))
	observe("Block.Ready", reader, (*Block).Ready, &Block{})
	observe("Block.Ready", reader, (*Block).Ready, &Block{strings.NewReader("x")})
	for _, d := range []string{"", "abc"} {
		observe("Reads", nil, func(s string) bool { return Reads([]byte(s)) }, d)
	}
}

// The rejected functions see a change that a copy would miss.
func TestStale(t *testing.T) {
	if Stale(1) != 2 || StaleList(5) != 5 || StaleCall(1) != 2 || StaleMap(6) != 6 || StaleAppend([]int32{1}, 9) != 9 {
		t.Fatal("a value behind an interface did not change")
	}
}
