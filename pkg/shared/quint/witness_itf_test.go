package quint

import (
	"encoding/json"
	"os"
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

// Quint 0.35.0 verify recovery.qnt --backend=apalache --main=recovery
// --max-steps=8 --no-invariant --observation=staleAfterRestart. The IR
// fixture is just the trace field from the same invocation's --out file.
func TestRecoveryWitness(t *testing.T) {
	read := func(name string) string {
		data, err := os.ReadFile("testdata/recovery." + name + ".json")
		if err != nil {
			t.Fatal(err)
		}
		return string(data)
	}
	raw, ir := read("itf"), read("ir")
	const a = `{"id":{"#bigint":"1"},"token":{"#bigint":"1"}}`
	const b = `{"id":{"#bigint":"2"},"token":{"#bigint":"1"}}`
	replace := func(s, from, to string) string {
		if !strings.Contains(s, from) {
			t.Fatalf("missing %s", from)
		}
		return strings.Replace(s, from, to, 1)
	}
	for _, input := range []string{raw, replace(raw, a+","+b, b+","+a), replace(raw, a, `{"token":{"#bigint":"1"},"id":{"#bigint":"1"}}`)} {
		for _, trace := range []json.RawMessage{nil, []byte(ir)} {
			if step, err := ValidateWitnessITF([]byte(input), trace, 8); err != nil || step != 8 {
				t.Fatalf("step %d: %v", step, err)
			}
		}
	}
	if _, err := ValidateWitnessITF([]byte(raw), []byte(ir), 7); err == nil {
		t.Fatal("accepted late witness")
	}
	for _, tc := range []struct {
		from, to string
		paired   bool
	}{
		{"Seq(Bool)", "Seq(Set(Unknown))", false},
		{"Seq(Bool)", strings.Repeat("Seq(", 18) + "Bool" + strings.Repeat(")", 18), false},
		{"id: Int, token: Int", "id: Int, id: Int", false},
		{"token: Int", "token: Bool", false},
		{a + "," + b, a + "," + a, false},
		{a, `{"id":1,"token":1,"token":1}`, false},
		{a, `{"#map":[["id",1],["token",1]]}`, false},
		{a, `{"id":1,"token":false}`, false},
		{`"#set":[]`, `"#tup":[]`, false},
		{`"index":8`, `"index":7`, false},
		{`[true,true,false]`, `[false,true,true]`, true},
		{`[true,true,false]`, `[true,false]`, true},
		{a, b, true},
	} {
		var trace json.RawMessage
		if tc.paired {
			trace = []byte(ir)
		}
		if _, err := ValidateWitnessITF([]byte(replace(raw, tc.from, tc.to)), trace, 8); err == nil {
			t.Errorf("accepted %s", tc.to)
		}
	}
	for _, tc := range [][2]string{{`"opcode":"Set"`, `"opcode":"List"`}, {`"value":"token"`, `"value":"id"`}, {`"opcode":"List"`, `"opcode":"Map"`}} {
		if _, err := ValidateWitnessITF([]byte(raw), []byte(replace(ir, tc[0], tc[1])), 8); err == nil {
			t.Errorf("accepted IR %s", tc[1])
		}
	}
}

func TestNestedWitnessLimits(t *testing.T) {
	const raw = `{"#meta":{"format":"ITF","varTypes":{"rows":"Seq({ xs: Set(Seq(Int)) })"}},"vars":["rows"],"states":[{"#meta":{"index":0},"rows":[{"xs":{"#set":[[],[1,1],[1,2]]}}]}]}`
	if _, err := ValidateWitnessITF([]byte(raw), nil, 0); err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct{ from, to, diagnosis string }{
		{"[1,2]", "[1,1]", "duplicate set element"},
		{"[1,2]", "[1,false]", "rows[0].xs["},
		{"Seq(Int)", "Seq(Variant)", "unsupported witness type"},
		{"[1,2]", strings.Repeat("[", 130) + strings.Repeat("]", 130), "depth"},
		{"[1,2]", "[" + strings.Repeat("1,", 65536) + "1]", "collection too large"},
		{"[1,2]", "[" + strings.Repeat("9", 4097) + "]", "oversized integer"},
	} {
		_, err := ValidateWitnessITF([]byte(strings.Replace(raw, tc.from, tc.to, 1)), nil, 0)
		if err == nil || !strings.Contains(err.Error(), tc.diagnosis) {
			t.Errorf("expected %q, got %v", tc.diagnosis, err)
		}
	}
	if _, err := ValidateWitnessITF(make([]byte, MaxWitnessBytes+1), nil, 0); err == nil || !strings.Contains(err.Error(), "8 MiB") {
		t.Fatal(err)
	}
}
