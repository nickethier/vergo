package quint

import (
	"context"
	"errors"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

const (
	bmcInit = `{"id":1,"name":"init","kind":"def","qualifier":"action","expr":{"kind":"bool","value":true}}`
	bmcStep = `{"id":2,"name":"step","kind":"def","qualifier":"action","expr":{"kind":"bool","value":true}}`
	bmcSafe = `{"id":3,"name":"safe","kind":"def","qualifier":"val","expr":{"kind":"bool","value":true}}`
	bmcGoal = `{"id":4,"name":"hit","kind":"def","qualifier":"observation","expr":{"kind":"name","name":"b"}}`
)

const bmcActions = `{"stage":"verifying","errors":[],"main":"m",
"table":{"11":` + bmcInit + `,"12":` + bmcStep + `,"13":` + bmcSafe + `,"14":` + bmcGoal + `},
"modules":[{"name":"m","declarations":[` + bmcInit + `,` + bmcStep + `,
 {"name":"q::init","kind":"def","qualifier":"action","expr":{"id":11,"kind":"name","name":"init"}},
 {"name":"q::step","kind":"def","qualifier":"action","expr":{"id":12,"kind":"name","name":"step"}},`

const bmcSafety = bmcActions + bmcSafe + `,
 {"name":"q::inv","kind":"def","qualifier":"val","expr":{"kind":"app","opcode":"and","args":[{"id":13,"kind":"name","name":"safe"}]}}
]}],"invariants":["safe"],"status":"ok"}`

const bmcObservation = bmcActions + bmcGoal + `,
 {"name":"q::noObservation0","kind":"def","qualifier":"val","expr":{"kind":"app","opcode":"not","args":[{"id":14,"kind":"name","name":"hit"}]}}
]}],"invariants":[],`

const bmcHit = bmcObservation + `"status":"observed","reached":["hit"],"trace":` + witnessIR + `}`
const bmcMiss = bmcObservation + `"status":"not observed","message":"Observation not reached"}`

func fakeBMC(t *testing.T, result, itf, exit string) *Runner {
	t.Helper()
	t.Setenv("RESULT", result)
	t.Setenv("WITNESS", itf)
	t.Setenv("EXIT", exit)
	return &Runner{Bin: writeFile(t, filepath.Join(t.TempDir(), "quint"), `#!/bin/sh
set -eu
case "$*" in
 "verify --server-endpoint=localhost:"[1-9]*" --backend=apalache --no-invariant --observation=hit --max-steps=1 --main=m --out-itf="*" --out="*" "*"/m.qnt") ;;
 "verify --server-endpoint=localhost:"[1-9]*" --backend=apalache --max-steps=1 --main=m --invariant=safe --out-itf="*" --out="*" "*"/m.qnt") ;;
 *) exit 2;;
esac
for arg; do
 case "$arg" in
  --out=*) printf '%s' "$RESULT" > "${arg#--out=}";;
  --out-itf=*) if [ -n "$WITNESS" ]; then printf '%s' "$WITNESS" > "${arg#--out-itf=}"; fi;;
 esac
done
exit "$EXIT"
`, 0700)}
}

func TestBMCObservation(t *testing.T) {
	opts := BMCOpts{Spec: "m.qnt", Main: "m", Invariant: "safe", MaxSteps: 1, RequireSelectors: true}
	r := fakeBMC(t, bmcHit, witnessITF, "0")
	got, err := r.CheckBMCObservation(t.Context(), opts, "hit")
	if err != nil || !got.Reached || got.Step != 1 || string(got.ITF) != witnessITF {
		t.Fatalf("hit: %+v, %v", got, err)
	}
	ctx, cancel := context.WithDeadline(t.Context(), time.Now().Add(-time.Second))
	defer cancel()
	if _, err := r.CheckBMCObservation(ctx, opts, "hit"); !errors.Is(err, context.DeadlineExceeded) {
		t.Fatalf("timeout: %v", err)
	}
	for _, name := range []string{"", "_", "x,hit", "a::b", "true or hit"} {
		if validBMCSelectors("m", name) {
			t.Errorf("accepted selector %q", name)
		}
	}
	r = fakeBMC(t, bmcMiss, "", "1")
	got, err = r.CheckBMCObservation(t.Context(), opts, "hit")
	if err != nil || got.Reached || got.ITF != nil {
		t.Fatalf("miss: %+v, %v", got, err)
	}
	for _, tc := range []struct{ name, output, itf, exit string }{
		{"missing ITF", bmcHit, "", "0"},
		{"malformed ITF", bmcHit, "{}", "0"},
		{"wrong trace", bmcHit, strings.Replace(witnessITF, `"b":true`, `"b":false`, 1), "0"},
		{"miss with ITF", bmcMiss, witnessITF, "1"},
		{"bad exit", bmcHit, witnessITF, "1"},
		{"miss with success", bmcMiss, "", "0"},
		{"wrong verdict", bmcSafety, witnessITF, "0"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			r := fakeBMC(t, tc.output, tc.itf, tc.exit)
			if got, err := r.CheckBMCObservation(t.Context(), opts, "hit"); err == nil || got != nil {
				t.Fatalf("accepted %+v", got)
			}
		})
	}
}

func TestBMCObservationSelectors(t *testing.T) {
	opts := BMCOpts{Main: "m", Invariant: "safe", MaxSteps: 1}
	for _, tc := range []struct{ from, to string }{
		{`"stage":"verifying"`, `"stage":"running"`},
		{`"main":"m"`, `"main":"other"`},
		{`"name":"step"`, `"name":"init"`},
		{`"q::init"`, `"q::step"`},
		{`"id":11`, `"id":12`},
		{`"id":12`, `"id":11`},
		{`"id":14`, `"id":12`},
		{`"14":` + bmcGoal, `"14":` + bmcSafe},
		{`"id":4`, `"id":8`},
		{`"qualifier":"observation"`, `"qualifier":"val"`},
		{`"opcode":"not"`, `"opcode":"and"`},
		{`"opcode":"not"`, `"opcode":"and","opcode":"not"`},
		{`"q::noObservation0"`, `"q::noObservation1"`},
		{`"kind":"name","name":"hit"`, `"kind":"name","name":"other"`},
		{`"reached":["hit"]`, `"reached":["hit","other"]`},
		{`"reached":["hit"]`, `"reached":["other"]`},
		{`"trace":`, `"ignored":`},
		{`"invariants":[]`, `"invariants":["safe"]`},
		{`"errors":[]`, `"errors":[{}]`},
		{`"errors":[]`, `"errors":null`},
		{`"errors":[]`, `"errors":[],"violated":["bad"]`},
	} {
		body := strings.Replace(bmcHit, tc.from, tc.to, 1)
		if _, err := checkBMCStage(jsonOutput{raw: []byte(body), status: "observed"}, opts, "hit"); err == nil {
			t.Errorf("accepted %s replaced with %s", tc.from, tc.to)
		}
	}
}

func TestBMCObservationExpression(t *testing.T) {
	for _, kind := range []string{`false`, `"bogus"`} {
		// Corrupt both copies so the resolver table still agrees.
		body := strings.ReplaceAll(bmcHit, `"kind":"name","name":"b"`, `"kind":`+kind)
		if _, err := checkBMCStage(jsonOutput{raw: []byte(body), status: "observed"}, BMCOpts{Main: "m"}, "hit"); err == nil {
			t.Errorf("accepted observation expression kind %s", kind)
		}
	}
}

func TestBMCSafetySelectors(t *testing.T) {
	opts := BMCOpts{Spec: "m.qnt", Main: "m", Invariant: "safe", MaxSteps: 1, RequireSelectors: true}
	r := fakeBMC(t, bmcSafety, "", "0")
	if got, err := r.VerifyBMC(t.Context(), opts); err != nil || got.Status != "checked_bounded" {
		t.Fatalf("safety: %+v, %v", got, err)
	}
	for _, tc := range []struct {
		name, output, itf string
		strict            bool
	}{
		{"wrong selector", strings.Replace(bmcSafety, `"safe"`, `"other"`, 1), "", true},
		{"redirected invariant", strings.Replace(bmcSafety, `"id":13`, `"id":12`, 1), "", true},
		{"wrong list", strings.Replace(bmcSafety, `["safe"]`, `["other"]`, 1), "", true},
		{"missing selectors", `{"status":"ok"}`, "", true},
		{"unexpected ITF", bmcSafety, witnessITF, false},
		{"contradictory verdict", `{"status":"ok","violated":["safe"]}`, "", false},
		{"unexpected trace", `{"status":"ok","trace":[{}]}`, "", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			opts.RequireSelectors = tc.strict
			r := fakeBMC(t, tc.output, tc.itf, "0")
			if got, err := r.VerifyBMC(t.Context(), opts); err == nil || got != nil {
				t.Fatalf("accepted %+v", got)
			}
		})
	}
}
