package quint

import (
	"encoding/json"
	"strings"
	"testing"
)

const witnessITF = `{
  "#meta":{"format":"ITF","varTypes":{"x":"Int","b":"Bool","s":"Str"}},
  "vars":["x","b","s"],
  "states":[
    {"#meta":{"index":0},"x":{"#bigint":"-9007199254740993"},"b":false,"s":"zero"},
    {"#meta":{"index":1},"x":{"#bigint":"2"},"b":true,"s":"one"}
  ]
}`

// The native trace uses a different field order than the ITF and an
// integer that would silently lose precision in a float64.
const witnessIR = `[
  {"id":0,"kind":"app","opcode":"Rec","args":[
    {"id":0,"kind":"str","value":"b"},{"id":0,"kind":"bool","value":false},
    {"id":0,"kind":"str","value":"x"},{"id":0,"kind":"int","value":-9007199254740993},
    {"id":0,"kind":"str","value":"s"},{"id":0,"kind":"str","value":"zero"}
  ]},
  {"id":0,"kind":"app","opcode":"Rec","args":[
    {"id":0,"kind":"str","value":"b"},{"id":0,"kind":"bool","value":true},
    {"id":0,"kind":"str","value":"x"},{"id":0,"kind":"int","value":2},
    {"id":0,"kind":"str","value":"s"},{"id":0,"kind":"str","value":"one"}
  ]}
]`

func TestValidateWitnessITF(t *testing.T) {
	for _, trace := range []json.RawMessage{nil, []byte(witnessIR)} {
		if got, err := ValidateWitnessITF([]byte(witnessITF), trace, 1); err != nil || got != 1 {
			t.Fatalf("valid trace: step %d, err %v", got, err)
		}
		if _, err := ValidateWitnessITF([]byte(witnessITF), trace, 0); err == nil {
			t.Fatal("accepted witness beyond bound")
		}
	}
	zero := witnessITF[:strings.Index(witnessITF, ",\n    {")] + "]}"
	ir := witnessIR[:strings.Index(witnessIR, ",\n  {")] + "]"
	if got, err := ValidateWitnessITF([]byte(zero), []byte(ir), 1); err != nil || got != 0 {
		t.Fatalf("initial state witness: step %d, err %v", got, err)
	}
	if _, err := ValidateWitnessITF([]byte(zero), []byte(witnessIR), 1); err == nil {
		t.Fatal("accepted mismatched lengths")
	}
}

func TestWitnessRejectsInvalidITF(t *testing.T) {
	for _, tt := range []struct{ from, to string }{
		{`"format":"ITF"`, `"format":"ITF","status":"violation"`},
		{`"format":"ITF"`, `"format":"other"`},
		{`"format":"ITF"`, `"format":"ITF","description":[]`},
		{`"format":"ITF"`, `"format":"ITF","format-description":{}`},
		{`"vars"`, `"Vars"`},
		{`"x","b","s"`, `"x","x","s"`},
		{`"x":"Int"`, `"x":"Bool"`},
		{`"s":"Str"`, `"z":"Str"`},
		{`"#meta":{"index":0},`, ` `},
		{`"index":0`, `"index":1`},
		{`"index":1`, `"index":0,"index":1`},
		{`"b":true`, `"b":false,"b":true`},
		{`"b":true`, `"b":null`},
		{`"b":true`, `"b":true,"extra":true`},
		{`"b":true`, `"b":true,"mbt::actionTaken":"tick"`},
		{`,"s":"one"`, ``},
		{`"one"`, `"\ud800"`},
		{`"one"`, `"one" trailing`},
		{`"one"`, `["one"]`},
		{`"#bigint":"2"`, `"#bigint":"1","#bigint":"2"`},
		{`"#bigint":"2"`, `"#bigint":"2.0"`},
	} {
		raw := strings.Replace(witnessITF, tt.from, tt.to, 1)
		if _, err := ValidateWitnessITF([]byte(raw), nil, 1); err == nil {
			t.Errorf("accepted ITF replacing %s with %s", tt.from, tt.to)
		}
	}
	for _, malformed := range []string{"", "null", witnessITF + "{}", witnessITF + "\xff",
		`{"#meta":{"format":"ITF","varTypes":{"x":"Bool"}},"vars":["x"],"states":[]}`,
		`{"#meta":{"format":"ITF","varTypes":{}},"vars":[],"states":[{"#meta":{"index":0}}]}`,
	} {
		if _, err := ValidateWitnessITF([]byte(malformed), nil, 1); err == nil {
			t.Errorf("accepted malformed ITF %q", malformed)
		}
	}
}

func TestWitnessRejectsInvalidIR(t *testing.T) {
	for _, tt := range []struct{ from, to string }{
		{`"Rec"`, `"List"`},
		{`"app"`, `"str"`},
		{`"id":0,`, ``},
		{`"id":0`, `"id":0,"id":0`},
		{`"x"`, `"b"`},
		{`"b"`, `"z"`},
		{`"kind":"int"`, `"kind":"str"`},
		{`-9007199254740993`, `-9007199254740992`},
		{`true`, `false`},
		{`"one"`, `"two"`},
		{`"one"`, `"one","other":"two"`},
		{`,"value":"one"`, ``},
		{witnessIR, "null"},
	} {
		ir := strings.Replace(witnessIR, tt.from, tt.to, 1)
		if _, err := ValidateWitnessITF([]byte(witnessITF), []byte(ir), 1); err == nil {
			t.Errorf("accepted IR replacing %s with %s", tt.from, tt.to)
		}
	}
}
