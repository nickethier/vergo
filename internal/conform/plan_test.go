package conform

import (
	"bytes"
	"encoding/json"
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/manifest"
	"os"
	"reflect"
	"strings"
	"testing"
)

func TestTakePlan(t *testing.T) {
	const root = "../../testdata/module"
	t.Setenv("GOARCH", "amd64")
	t.Setenv("GOOS", "linux")
	m, err := manifest.Load(root)
	if err != nil {
		t.Fatal(err)
	}
	target := m.Targets[0]
	p, err := core.Load(root, target.Package, target.Func)
	if err != nil {
		t.Fatal(err)
	}
	plan, err := NewPlan(target, "linux/amd64", p)
	if err != nil {
		t.Fatal(err)
	}
	if err := plan.ValidateProgram(p); err != nil {
		t.Fatal(err)
	}
	stale := plan
	stale.Results = nil
	if stale.ValidateProgram(p) == nil {
		t.Fatal("accepted stale plan")
	}
	if !plan.Receiver || len(plan.PostState) != 0 || len(plan.Inputs) != 2 || plan.Inputs[0].Path != "input[0].Remaining" || len(plan.Results) != 2 || plan.Results[0].Path != "result[0].Remaining" || plan.Results[1].Type != "bool" {
		t.Fatal(plan)
	}
	if _, err := NewPlan(target, "linux/386", p); err == nil {
		t.Fatal("accepted wrong width")
	}
	if _, err := NewPlan(m.Targets[1], "linux/amd64", p); err == nil {
		t.Fatal("accepted machine")
	}
	data, err := os.ReadFile("testdata/take.json")
	if err != nil {
		t.Fatal(err)
	}
	var r Record
	if err := json.Unmarshal(data, &r); err != nil {
		t.Fatal(err)
	}
	a := Artifact{Version: Version, Plan: plan, Evidence: Evidence{"build", "model", "contract", 1, ^uint64(0)}, Records: []Record{r}}
	encode := func() []byte {
		b, err := json.Marshal(a)
		if err != nil {
			t.Fatal(err)
		}
		return b
	}
	b := encode()
	if got, err := plan.Decode(bytes.NewReader(b)); err != nil || !reflect.DeepEqual(a, got) {
		t.Fatal(got, err)
	}
	for _, bad := range []string{string(b) + "{}", strings.Replace(string(b), `"version":1`, `"version":2`, 1), strings.Replace(string(b), "equal", "other", 1), strings.Replace(string(b), "inputs", "typo", 1)} {
		if _, err := plan.Decode(strings.NewReader(bad)); err == nil {
			t.Fatal("accepted malformed replay", bad)
		}
	}
	a.Records = append(a.Records, r)
	if _, err := plan.Decode(bytes.NewReader(encode())); err == nil {
		t.Fatal("accepted duplicate IDs")
	}
	r.Go.Results[1] = "false"
	if err := plan.ValidateObservation(r.Go); err != nil {
		t.Fatal(err)
	}
	r.Go.Results = r.Go.Results[:1]
	if plan.ValidateObservation(r.Go) == nil {
		t.Fatal("accepted absent bool")
	}
}

func TestScalarWire(t *testing.T) {
	for _, tc := range []struct {
		bits               int
		min, max, overflow string
	}{
		{32, "-2147483648", "4294967295", "4294967296"},
		{64, "-9223372036854775808", "18446744073709551615", "18446744073709551616"},
	} {
		p := &core.Program{Bits: tc.bits}
		fs, err := fields(p, "input", []string{"int", "uint", "uint64", "bool"})
		if err != nil {
			t.Fatal(err)
		}
		plan := Plan{Inputs: fs}
		c := Case{Version, "bounds", []string{tc.min, tc.max, "18446744073709551615", "false"}}
		b, err := json.Marshal(c)
		if err != nil {
			t.Fatal(err)
		}
		var got Case
		if err := json.Unmarshal(b, &got); err != nil || !reflect.DeepEqual(got, c) || plan.ValidateCase(got) != nil {
			t.Fatal(got, err)
		}
		for _, bad := range []string{tc.overflow, "-1", "00", "+1", ""} {
			got.Inputs[1] = bad
			if plan.ValidateCase(got) == nil {
				t.Fatal("accepted", bad)
			}
		}
		if _, err := fields(p, "input", []string{"[]uint64"}); err == nil {
			t.Fatal("accepted slice")
		}
	}
}
