package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"os"
	"testing"

	"github.com/nickethier/vergo/internal/conform"
)

func TestConformFuzzReplay(t *testing.T) {
	requireLeanForVerify(t)
	replayFixture(t)
	writeVerifyFixture(t, "domain.json", `{"bounds":{"input[0]":{"min":"25","max":"26"}}}`)
	writeVerifyFixture(t, "Admit.lean", `def admit (xs : List String) : Bool := xs == ["26"]`)
	var buf bytes.Buffer
	if err := run([]string{"conform", "-target", "left", "-domain", "domain.json", "-admit", "Admit.lean", "-fuzz", "30s", "-samples", "32", "--json"}, &buf); err != nil {
		t.Fatal(err, buf.String())
	}
	var out struct{ Result []sampleReport }
	if err := json.Unmarshal(buf.Bytes(), &out); err != nil || len(out.Result) != 1 {
		t.Fatal(err, buf.String())
	}
	r := out.Result[0]
	if r.Compared != 1 || r.Discarded["admission"] != 1 || r.Discarded["duplicate"] != 30 || r.Fuzz == nil || r.Fuzz.Executions != 1 || r.Fuzz.Artifact == "" {
		t.Fatal(buf.String())
	}
	data, err := os.ReadFile(r.Fuzz.Artifact)
	if err != nil {
		t.Fatal(err)
	}
	var a conform.Artifact
	if err := json.Unmarshal(data, &a); err != nil || a.Bounds["input[0]"].Min != "25" || a.AdmissionSHA256 == "" || len(a.Records) != 1 || a.Records[0].Case.Inputs[0] != "26" {
		t.Fatal(err, a)
	}
	buf.Reset()
	if err := run([]string{"replay", r.Fuzz.Artifact, "--json"}, &buf); err != nil {
		t.Fatal(err, buf.String())
	}
	var replay struct{ Result replayReport }
	if err := json.Unmarshal(buf.Bytes(), &replay); err != nil || replay.Result.Reproduced != 1 {
		t.Fatal(err, buf.String())
	}
}

func TestConformFuzzLimits(t *testing.T) {
	for _, args := range [][]string{{"-fuzz", "0s"}, {"-fuzz", "7m"}, {"-fuzz", "5s", "-samples", "10001"}, {"-fuzz", "1s", "-traces", "1"}} {
		var failure *moduleFailure
		if _, _, err := conformModule(t.TempDir(), append([]string{"-target", "left"}, args...)); !errors.As(err, &failure) || failure.Code != "invalid_arguments" {
			t.Fatal(args, err)
		}
	}
}
