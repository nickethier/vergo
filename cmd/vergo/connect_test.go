package main

import (
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/manifest"
	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/shared/quint"
)

func TestConnectNames(t *testing.T) {
	str, integer := quint.Type{Kind: "str"}, quint.Type{Kind: "int"}
	set := quint.Type{Kind: "set", Elem: &str}
	model := &quint.Outline{
		Module: "my_model",
		Vars: []quint.OutlineVar{
			{Name: "m::a::up", Type: integer}, {Name: "m::b::up", Type: integer}, {Name: "m::a::nextID", Type: integer},
			{Name: "aB", Type: set}, {Name: "id", Type: str}, {Name: "_x_y", Type: quint.Type{Kind: "fun", Arg: &integer, Res: &str}},
		},
		Actions: []quint.OutlineAction{{Name: "go", Picks: []quint.OutlineVar{{Name: "nodes", Type: set}, {Name: "id", Type: integer}}}},
	}
	f, err := connectDriver(model)
	if err != nil {
		t.Fatal(err)
	}
	var got []string
	for _, v := range append(f.Vars, f.Actions[0].Picks...) {
		got = append(got, strings.TrimSpace(v.Field+" "+v.Type+" "+v.Tag))
	}
	want := []string{
		"Up int `json:\"m::a::up\"`", "Up_ int `json:\"m::b::up\"`", "NextID int",
		"AB itf.Set `json:\"aB\"`", "ID string", "XY map[int]string `json:\"_x_y\"`",
		"Nodes []string `quint:\"nodes,set\"`", "ID int",
	}
	if strings.Join(got, "\n") != strings.Join(want, "\n") {
		t.Fatalf("got\n%s\nwant\n%s", strings.Join(got, "\n"), strings.Join(want, "\n"))
	}
	if f.Test != "TestMyModelMBT" || f.State != "myModelState" {
		t.Fatalf("got %+v", f)
	}
	// Observe needs the names as the tags have them.
	f, err = connectDriver(model, "m::a::up", " id")
	if err != nil || strings.Join(f.Observe, " ") != "m::b::up nextID aB _x_y" || len(f.Vars) != 4 || strings.Join(f.Omitted, " ") != "m::a::up id" {
		t.Fatal(f, err)
	}
	for _, name := range []string{"up", "", "missing"} {
		if _, err := connectDriver(model, name); err == nil {
			t.Errorf("omitted %q", name)
		}
	}
	model.Actions[0].Picks[0].Type = quint.Type{Kind: "var", Name: "t0"}
	if _, err := connectDriver(model); err == nil {
		t.Fatal("accepted a pick without a type")
	}
}

// A record type that the model names becomes one Go type.
func TestConnectRecords(t *testing.T) {
	integer := quint.Type{Kind: "int"}
	record := func(fields ...quint.RowField) quint.Type {
		return quint.Type{Kind: "rec", Fields: &quint.Row{Kind: "row", Fields: fields}}
	}
	entry := record(quint.RowField{Name: "term_no", Type: integer}, quint.RowField{Name: "company", Type: integer})
	call := record(quint.RowField{Name: "entries", Type: quint.Type{Kind: "list", Elem: &entry}})
	model := &quint.Outline{
		Module: "log",
		Vars: []quint.OutlineVar{
			{Name: "entries", Type: quint.Type{Kind: "list", Elem: &entry}},
			{Name: "calls", Type: quint.Type{Kind: "set", Elem: &call}},
		},
		Actions: []quint.OutlineAction{
			{Name: "send", Picks: []quint.OutlineVar{{Name: "call", Type: call}}},
			{Name: "other", Picks: []quint.OutlineVar{{Name: "x", Type: record(quint.RowField{Name: "n", Type: integer})}}},
		},
		// State clashes with the type for the model's state.
		Records: []quint.OutlineVar{{Name: "Call", Type: call}, {Name: "State", Type: entry}, {Name: "Unused", Type: record()}},
	}
	f, err := connectDriver(model)
	if err != nil {
		t.Fatal(err)
	}
	var got []string
	for _, v := range append(append(f.Vars, f.Actions[0].Picks...), f.Actions[1].Picks...) {
		got = append(got, strings.TrimSpace(v.Field+" "+v.Type+" // "+v.Comment))
	}
	for _, r := range f.Records {
		got = append(got, r.Go+" "+r.Type)
	}
	want := []string{
		"Entries []logState_ // List[State]", "Calls itf.Set // Set[Call]", "Call logCall //",
		"X struct {\nN int\n} // { n: int }",
		"logCall struct {\nEntries []logState_\n}",
		"logState_ struct {\nTermNo int `json:\"term_no\" quint:\"term_no\"`\nCompany int\n}",
	}
	if strings.Join(got, "\n") != strings.Join(want, "\n") {
		t.Fatalf("got\n%s\nwant\n%s", strings.Join(got, "\n"), strings.Join(want, "\n"))
	}
}

// Names that need no tag must survive the round trip through pkg/itf.
func TestConnectPlainNames(t *testing.T) {
	for _, name := range []string{"id", "x", "nextID", "poolA", "up2", "n1"} {
		if !plainName(name) {
			t.Errorf("%s needs no tag", name)
		}
	}
	diffs, err := itf.DiffState(map[string]any{"id": true, "x": true, "nextID": true, "poolA": true}, struct{ ID, X, NextID, PoolA bool }{true, true, true, true}, nil)
	if err != nil || len(diffs) != 0 {
		t.Fatal(diffs, err)
	}
}

func TestConnect(t *testing.T) {
	requireQuint(t)
	repo, err := filepath.Abs("../..")
	if err != nil {
		t.Fatal(err)
	}
	root := newMultiEngineModule(t)
	connect := func(code string, args ...string) json.RawMessage {
		t.Helper()
		return moduleJSON(t, code, append([]string{"connect"}, args...)...)
	}
	// A model with constants, in a directory below the Go code.
	writeModuleFile(t, root, "pool/verify/pool.qnt", `module pool {
  const SIZE: int
  var free: int
  var users: Set[str]
  action init = all { free' = SIZE, users' = Set() }
  action take = {
    nondet user = Set("a", "b").exclude(users).oneOf()
    all { free > 0, free' = free - 1, users' = users.union(Set(user)) }
  }
  action giveBack = {
    nondet user = users.oneOf()
    all { free' = free + 1, users' = users.exclude(Set(user)) }
  }
  action grow = all { free > SIZE, free' = free + 1, users' = users }
  action step = any { take, giveBack, grow }
  val safe = free >= 0
  val number = free
  val full = free == SIZE
}
module pool2 { import pool(SIZE = 2).* }
module pool3 { import pool(SIZE = 3).* }
`)
	writeModuleFile(t, root, "pool/pool.go", `package pool

type Pool struct {
	Free  int
	Users map[string]bool
}

func (p *Pool) Take(u string) { p.Free--; p.Users[u] = true }
func (p *Pool) Give(u string) { p.Free++; delete(p.Users, u) }
`)
	args := []string{"-spec", "pool/verify/pool.qnt", "-module", "pool2"}
	connect("invalid_arguments", "-invariant", "safe")
	connect("invalid_arguments", args...)
	connect("model_error", append(args, "-invariant", "missing")...)
	connect("invalid_arguments", "-spec", "../pool.qnt", "-invariant", "safe")
	refused := func(want string, args ...string) {
		t.Helper()
		if _, _, err := dispatchModule("connect", args, nil); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%v: want %q, got %v", args, want, err)
		}
	}
	refused("there is no file pool.qnt", "-spec", "pool.qnt", "-invariant", "safe")
	refused("type is int", append(args, "-invariant", "number")...)
	refused("<-- the invariant is false here", append(args, "-invariant", "full")...)
	refused(`no variable "size". It has free, users`, append(args, "-invariant", "safe", "-omit", "size")...)
	refused("leaves no variable", append(args, "-invariant", "safe", "-omit", "users,free")...)
	writeModuleFile(t, root, "empty/empty.qnt", "module empty { var x: int\n action step = x' = 1 }")
	writeModuleFile(t, root, "empty/stuck.qnt", `module stuck {
  var sent: int
  action init = sent' = 0
  action send = sent' = sent + 1
  action drop(i) = all { i < sent, sent' = sent }
  action step = { nondet id = 0.to(sent - 1).oneOf() any { send, drop(id) } }
}`)
	refused("no random run of the model took a step", "-spec", "empty/stuck.qnt", "-invariant", "true")
	refused("the model needs an action named init", "-spec", "empty/empty.qnt", "-invariant", "true")
	if _, err := os.Stat("pool/testdata"); err == nil {
		t.Fatal("a refused command made a directory")
	}
	if _, err := os.Stat("vergo.yaml"); err == nil {
		t.Fatal("a refused command wrote vergo.yaml")
	}
	args = append(args, "-invariant", "safe")
	var out connectReport
	if err := json.Unmarshal(connect("", args...), &out); err != nil || out.Test != "pool/pool2_mbt_test.go" {
		t.Fatal(out, err)
	}
	connect("target_exists", args...)

	r := checkReport(t, moduleJSON(t, "verification_failed", "verify"))
	if c := findCheck(t, r, "pool2-go"); r.Passed != 1 || !strings.Contains(c.Error, "TODO: read the state") {
		t.Fatalf("got %+v", c)
	}
	code := readModuleFile(t, root, out.Test)
	for _, edit := range [][2]string{
		{"// TODO: add the service under test.", "pool *Pool"},
		{"// TODO: start the service.", "d.pool = &Pool{Free: 2, Users: map[string]bool{}}"},
		{`return errors.New("TODO: call your code for take")`, "d.pool.Take(in.User); return nil"},
		{`return errors.New("TODO: call your code for giveBack")`, "d.pool.Give(in.User); return nil"},
		{`return pool2State{}, errors.New("TODO: read the state from your code")`, "return pool2State{d.pool.Free, itf.SetOf(slices.Collect(maps.Keys(d.pool.Users))...)}, nil"},
		{`"errors"`, "\"errors\"\n\t\"maps\"\n\t\"slices\""},
	} {
		if !strings.Contains(code, edit[0]) {
			t.Fatalf("no %s in\n%s", edit[0], code)
		}
		code = strings.Replace(code, edit[0], edit[1], 1)
	}
	writeModuleFile(t, root, out.Test, code)
	// The model can never grow the pool, and the generated gate says so.
	r = checkReport(t, moduleJSON(t, "verification_failed", "verify"))
	if c := findCheck(t, r, "pool2-go"); !strings.Contains(c.Error, `"grow" happened in 0 of 500 sequences`) {
		t.Fatal(c.Error)
	}
	// Without the gate the result still names the step.
	writeModuleFile(t, root, out.Test, strings.Replace(code, `mbt.Action("grow").AtLeast(1)`, `mbt.Action("take").AtLeast(1)`, 1))
	if _, text, err := dispatchModule("verify", nil, nil); err != nil || !strings.Contains(text, "never tested, because no sequence reached them: grow") {
		t.Fatal(text, err)
	}

	t.Setenv("CGO_ENABLED", "0")
	if c := findCheck(t, checkReport(t, moduleJSON(t, "verification_failed", "verify", "pool2-go")), "pool2-go"); !strings.Contains(c.Error, "needs a C compiler") {
		t.Fatal(c.Error)
	}

	// Every kind of type must give a file that compiles.
	for _, spec := range []string{"pkg/shared/quint/testdata/steps.qnt", "examples/distributed/fenced/verify/joint.qnt"} {
		data := readModuleFile(t, repo, spec)
		data = strings.ReplaceAll(data, `"../../../../specs/`, `"./`)
		writeModuleFile(t, root, "types/"+filepath.Base(spec), data)
	}
	for _, name := range []string{"network", "recovery", "fencing"} {
		writeModuleFile(t, root, "types/"+name+".qnt", readModuleFile(t, repo, "specs/"+name+".qnt"))
	}
	connect("", "-spec", "types/steps.qnt", "-invariant", "safe")
	connect("", "-spec", "types/joint.qnt", "-invariant", "safe")
	connect("", "-spec", "pool/verify/pool.qnt", "-module", "pool3", "-dir", "types", "-invariant", "safe", "-omit", "users")
	if code := readModuleFile(t, root, "types/pool3_mbt_test.go"); !strings.Contains(code, `Observe:   []string{"free"}`) || strings.Contains(code, "Users") {
		t.Fatal(code)
	}
	if b, err := exec.Command("go", "vet", "./types").CombinedOutput(); err != nil {
		t.Fatalf("%v\n%s", err, b)
	}
	if f, err := manifest.Load(root); err != nil || len(f.Targets) != 8 {
		t.Fatal(f, err)
	}
	// The test file exists although its targets do not.
	if err := os.Remove("vergo.yaml"); err != nil {
		t.Fatal(err)
	}
	connect("already_connected", args...)
	if _, err := os.Stat("vergo.yaml"); err == nil {
		t.Fatal("a refused command left vergo.yaml")
	}
}
