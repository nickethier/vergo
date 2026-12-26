package itf

import (
	"encoding/json"
	"math"
	"math/big"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"
)

func TestParseAndReadPicks(t *testing.T) {
	trace, err := Parse([]byte(`{"#meta":{"format":"ITF"},"vars":["data"],"states":[{"#meta":{"index":7},"mbt::actionTaken":"Step","mbt::nondetPicks":{"#map":[["max",{"tag":"Some","value":{"#bigint":"18446744073709551615"}}],["over",{"#bigint":"18446744073709551616"}],["neg",{"#bigint":"-1"}],["none",{"tag":"None","value":{"#tup":[]}}],["text","ok"],["flag",true],["count",42]]},"data":{"tuple":{"#tup":[false,"a"]},"unit":{"tag":"Done","value":{"#tup":[]}},"record":{"tag":"NotVariant","value":1,"extra":true},"empty":{"#map":[]},"mixed":{"#map":[[false,"no"],[true,"yes"]]}}}]}`))
	if err != nil {
		t.Fatal(err)
	}
	if trace.Meta["format"] != "ITF" || !reflect.DeepEqual(trace.Vars, []string{"data"}) || len(trace.States) != 1 {
		t.Fatal(trace)
	}
	s := trace.States[0]
	if s.Index != 7 || s.Action != "Step" || len(s.Vars) != 1 {
		t.Fatal(s)
	}
	d := s.Vars["data"].(map[string]any)
	if !reflect.DeepEqual(d["tuple"], Tuple{[]any{false, "a"}}) || !d["unit"].(Variant).IsUnit() || d["record"].(map[string]any)["tag"] != "NotVariant" || !reflect.DeepEqual(d["empty"], map[string]any{}) || !reflect.DeepEqual(d["mixed"], Map{[]MapEntry{{false, "no"}, {true, "yes"}}}) {
		t.Fatal(d)
	}
	p := s.Picks
	if p.Has("none") || !p.Has("max") || !reflect.DeepEqual(p.Keys(), []string{"count", "flag", "max", "neg", "over", "text"}) {
		t.Fatal(p)
	}
	if raw, ok := p.Raw("text"); !ok || raw != "ok" {
		t.Fatal(raw, ok)
	}
	r := p.Reader()
	if r.Uint64("max") != math.MaxUint64 || r.BigInt("over").String() != "18446744073709551616" || r.Int("count") != 42 || r.Int64("neg") != -1 || r.String("text") != "ok" || !r.Bool("flag") || r.Value("flag") != true || r.Err() != nil {
		t.Fatal(r.Err())
	}
	for _, tt := range []struct {
		key, reason string
		read        func(*PickReader)
	}{
		{"none", "missing", func(r *PickReader) { r.Value("none") }},
		{"text", "integer", func(r *PickReader) { r.Int("text") }},
		{"max", "overflow", func(r *PickReader) { r.Int64("max") }},
		{"over", "overflow", func(r *PickReader) { r.Uint64("over") }},
		{"neg", "negative", func(r *PickReader) { r.Uint64("neg") }},
	} {
		r := p.Reader()
		tt.read(r)
		r.Bool("missing")
		if err := r.Err(); err == nil || !strings.Contains(err.Error(), tt.key) || !strings.Contains(err.Error(), tt.reason) {
			t.Errorf("%s: %v", tt.key, err)
		}
	}
}

func TestParseCanonicalCollections(t *testing.T) {
	a := `{"#set":[{"#set":["b","a"]},{"#map":[[true,2],[false,1]]}]}`
	b := `{"#set":[{"#map":[[false,1],[true,2]]},{"#set":["a","b"]}]}`
	parse := func(v string) any {
		t.Helper()
		tr, err := Parse([]byte(`{"states":[{"x":` + v + `}]}`))
		if err != nil {
			t.Fatal(err)
		}
		return tr.States[0].Vars["x"]
	}
	if !reflect.DeepEqual(parse(a), parse(b)) {
		t.Fatal("equivalent collections decoded differently")
	}
	if got := parse(`{"#map":[["a",true]]}`); !reflect.DeepEqual(got, map[string]any{"a": true}) {
		t.Fatal(got)
	}
	for _, input := range []string{
		`{"states":[{"x":[{"#unserializable":"opaque"}]}]}`,
		`{"states":[{"x":{"#map":[[1]]}}]}`,
		`{"states":[{"x":{"#bigint":"invalid"}}]}`,
		`{"#meta":{"format":"other"},"states":[]}`,
		`{"states":[]} {}`,
	} {
		if _, err := Parse([]byte(input)); err == nil {
			t.Errorf("accepted %s", input)
		}
	}
}

func TestReadDir(t *testing.T) {
	dir := t.TempDir()
	for _, name := range []string{"trace_10.itf.json", "trace_2.itf.json", "skip.json"} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(`{"states":[]}`), 0600); err != nil {
			t.Fatal(err)
		}
	}
	traces, err := ReadDir(dir)
	if err != nil {
		t.Fatal(err)
	}
	if len(traces) != 2 || traces[0].Path != filepath.Join(dir, "trace_2.itf.json") || traces[1].Path != filepath.Join(dir, "trace_10.itf.json") || traces[0].Trace == nil {
		t.Fatal(traces)
	}
}

func TestCanonicalizeAndDiffState(t *testing.T) {
	type Status struct {
		Ready   bool   `json:"ready,omitempty"`
		Count   uint64 `json:"total"`
		UserID  string
		Ignored int `json:"-"`
		hidden  int
	}
	snapshot := struct {
		Status *Status
		Items  map[string]bool
		List   []int
	}{Status: &Status{Count: math.MaxUint64}, Items: map[string]bool{"new": true}}
	want := map[string]any{
		"status": map[string]any{"ready": false, "total": new(big.Int).SetUint64(math.MaxUint64), "userID": ""},
		"items":  map[string]any{"old": true, "new": false},
		"list":   []any{},
	}
	canonical, err := Canonicalize(snapshot)
	if err != nil {
		t.Fatal(err)
	}
	got := canonical.(map[string]any)
	if !reflect.DeepEqual(got["status"], want["status"]) || !reflect.DeepEqual(got["list"], want["list"]) {
		t.Fatal(got)
	}
	diffs, err := DiffState(want, snapshot, []string{"status", "list"})
	if err != nil || len(diffs) != 0 {
		t.Fatal(diffs, err)
	}
	diffs, err = DiffState(want, snapshot, nil)
	if err != nil || len(diffs) != 2 || diffs[0].Path != "items.new" || diffs[0].Kind != "mismatch" || diffs[1].Path != "items.old" || diffs[1].Kind != "missing" {
		t.Fatal(diffs, err)
	}
	diffs, err = DiffState(map[string]any{"items": map[string]any{}}, snapshot, []string{"items"})
	if err != nil || len(diffs) != 1 || diffs[0].Path != "items.new" || diffs[0].Kind != "unexpected" || !strings.Contains(FormatDiffs(diffs), "items.new") {
		t.Fatal(diffs, err)
	}
	if _, err = DiffState(want, snapshot, []string{"unknown"}); err == nil {
		t.Fatal("missing observed model key accepted")
	}
	v, err := Canonicalize(map[int]Tuple{1: {[]any{json.Number("18446744073709551616")}}})
	if err != nil || v.(Map).Entries[0].Value.(Tuple).Elements[0].(*big.Int).BitLen() != 65 {
		t.Fatal(v, err)
	}
}

func TestReadDirRejectsNonRegularTrace(t *testing.T) {
	dir := t.TempDir()
	target := filepath.Join(dir, "real.txt")
	if err := os.WriteFile(target, []byte("{}"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(target, filepath.Join(dir, "link.itf.json")); err != nil {
		t.Fatal(err)
	}
	if _, err := ReadDir(dir); err == nil {
		t.Fatal("ReadDir silently ignored symlinked .itf.json entry")
	}
}

func TestObserveSkipsUnsupportedFields(t *testing.T) {
	ch := make(chan int)
	for _, snapshot := range []any{
		&struct {
			Count  int
			Hidden chan int
		}{1, ch},
		map[string]any{"count": 1, "hidden": ch},
		Map{Entries: []MapEntry{{"count", 1}, {"hidden", ch}}},
	} {
		model := map[string]any{"count": big.NewInt(1)}
		if diffs, err := DiffState(model, snapshot, []string{"count"}); err != nil || len(diffs) != 0 {
			t.Fatalf("%T: %v, %v", snapshot, diffs, err)
		}
		if _, err := DiffState(model, snapshot, nil); err == nil {
			t.Fatalf("%T: expected unsupported field error", snapshot)
		}
	}
}

func TestQualifiedVariables(t *testing.T) {
	vars := map[string]any{"main::pool::free": big.NewInt(2), "main::a::up": true, "main::b::up": false}
	state := State{Vars: vars}
	if v, ok := state.Var("free"); !ok || v != vars["main::pool::free"] {
		t.Fatal(v, ok)
	}
	if _, ok := state.Var("up"); ok {
		t.Fatal("resolved an ambiguous name")
	}
	type snapshot struct {
		Free int
		A    bool `json:"main::a::up"`
		B    bool `json:"main::b::up"`
	}
	for _, tc := range []struct {
		got     any
		observe []string
		diffs   int
	}{
		{snapshot{2, true, false}, nil, 0},
		{snapshot{3, true, false}, nil, 1},
		{snapshot{2, true, false}, []string{"free"}, 0},
		{snapshot{3, true, false}, []string{"free", "main::b::up"}, 1},
		{map[string]any{"main::pool::free": 2, "main::a::up": true, "main::b::up": false}, nil, 0},
		{map[string]any{"free": 2, "up": true}, nil, 3},
	} {
		diffs, err := DiffState(vars, tc.got, tc.observe)
		if err != nil || len(diffs) != tc.diffs {
			t.Errorf("%v observing %v: got %v, %v", tc.got, tc.observe, diffs, err)
		}
	}
	if _, err := DiffState(vars, snapshot{}, []string{"up"}); err == nil {
		t.Fatal("observed an ambiguous name")
	}
}
