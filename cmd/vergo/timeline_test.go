package main

import (
	"encoding/json"
	"errors"
	"strings"
	"testing"
	"unicode/utf8"

	"github.com/nickethier/vergo/internal/conformance"
	"github.com/nickethier/vergo/internal/itf"
)

func TestReplayTimeline(t *testing.T) {
	root := newMultiEngineModule(t)
	writeModuleFile(t, root, "vergo.yaml", `version: 1
targets:
  - name: counter
    engine: go-conformance
    package: .
    race: false
    tests: [TestCounter]
`)
	writeModuleFile(t, root, "counter_test.go", brokenCampaign)
	writeModuleFile(t, root, "counter.qnt", "module counter {}")
	const path = "my 'trace' $(echo).json"
	writeModuleFile(t, root, path, `{"states":[
	  {"n":0},
	  {"n":0,"mbt::actionTaken":"old"},
	  {"n":0,"mbt::actionTaken":"acquire","mbt::nondetPicks":{"id":42}},
	  {"n":0,"mbt::actionTaken":"duplicate","mbt::nondetPicks":{"id":2}},
	  {"n":0,"mbt::actionTaken":"drop","mbt::nondetPicks":{"id":3}},
	  {"n":0,"mbt::actionTaken":"tick"},
	  {"n":1,"#meta":{"index":77},"mbt::actionTaken":"deliver","mbt::nondetPicks":{"id":{"tag":"Some","value":{"#bigint":"18446744073709551617"}},"x":{"tag":"None","value":{"#tup":[]}}}},
	  {"n":2,"mbt::actionTaken":"future"}
	]}`)
	args := []string{"-target", "counter", path}
	got, text, err := replayModule(root, args)
	if !errors.Is(err, errDivergence) {
		t.Fatal(err)
	}
	report := got.(conformance.ReplayResult)
	rows := report.Timeline
	if len(rows) != 7 || rows[0].Changes != "n = 0" || rows[2].PacketID != "" || rows[3].PacketID != "2" || rows[4].PacketID != "3" || rows[5].Mismatch || rows[6].Step != 6 || !rows[6].Mismatch || rows[6].Action != "deliver" || rows[6].Picks != `{"id": 18446744073709551617}` || rows[6].PacketID != "18446744073709551617" {
		t.Fatalf("timeline %+v", rows)
	}
	if report.ReplayCommand != `vergo replay -target counter -test TestCounter 'my '\''trace'\'' $(echo).json'` || !strings.Contains(text, report.ReplayCommand) || !strings.Contains(text, "6  deliver(id: 18446744073709551617)  n = 1   <-- they differ here") || !strings.Contains(text, "1  old() ") || strings.Contains(text, "future") {
		t.Fatal(text)
	}
	writeModuleFile(t, root, path, `{"states":[{"n":1},{"n":2,"mbt::actionTaken":"inc"}]}`)
	var initial conformance.ReplayResult
	if err := json.Unmarshal(moduleJSON(t, "replay_failed", append([]string{"replay"}, args...)...), &initial); err != nil {
		t.Fatal(err)
	}
	if len(initial.Timeline) != 1 || initial.Timeline[0].Step != 0 || initial.Timeline[0].Action != "reset" || !initial.Timeline[0].Mismatch || initial.ReplayCommand != report.ReplayCommand {
		t.Fatalf("initial mismatch %+v", initial)
	}
}

func TestReplayTimelineLimits(t *testing.T) {
	action := strings.Repeat("界", 1000)
	pick := strings.Repeat("界", 1000)
	tr, err := itf.Parse([]byte(`{"states":[{},{"mbt::actionTaken":"` + action + `","mbt::nondetPicks":{"x":"` + pick + `"}}]}`))
	if err != nil {
		t.Fatal(err)
	}
	rows := conformance.MismatchTimeline(tr, 1)
	text := conformance.FormatTimeline(rows, "")
	if len(text) > 700 || !strings.Contains(text, "(no change)") || !utf8.ValidString(text) || !strings.HasSuffix(rows[1].Action, "…") || !strings.HasSuffix(rows[1].Picks, "…") {
		t.Fatal(text)
	}
	if replayCommand("counter", "TestCounter", "bad\npath") != "" || !strings.HasSuffix(replayCommand("counter", "TestCounter", "-trace"), " ./-trace") {
		t.Fatal("unsafe command")
	}
}
