package main

import (
	"bytes"
	"encoding/json"
	"os"
	"testing"
)

func TestDomainCLI(t *testing.T) {
	requireLeanForVerify(t)
	t.Chdir("../../testdata/module")
	t.Setenv("GOWORK", "off")
	check := func(limit string, pass bool) sampleReport {
		t.Helper()
		var buf bytes.Buffer
		err := run([]string{"conform", "-target", "take", "-domain", "verify/TakeDomain.json", "-admit", "verify/TakeAdmission.lean", "-samples", limit, "--json"}, &buf)
		if (err == nil) != pass {
			t.Fatal(err, buf.String())
		}
		var out struct{ Result []sampleReport }
		if err := json.Unmarshal(buf.Bytes(), &out); err != nil || len(out.Result) != 1 || out.Result[0].Domain == nil {
			t.Fatal(err, buf.String())
		}
		return out.Result[0]
	}
	r := check("64", true)
	d := r.Domain
	if r.Attempts != 64 || r.Compared != 7 || r.Discarded["admission"] != 57 || d.Truncated || d.AdmissionSHA256 == "" || !d.Subset || len(d.Guards) != 2 || d.Guards[0].True != 1 || d.Guards[1].True != 0 || d.Guards[1].False != 7 {
		t.Fatal(r, d)
	}
	r = check("1", false)
	if r.Status != "incomplete" || !r.Domain.Truncated || r.Discarded["admission"] != 1 || r.Compared != 0 {
		t.Fatal(r)
	}
}

func TestDomainFiles(t *testing.T) {
	root := t.TempDir()
	if _, err := loadDomain(root, "", "predicate.lean"); err == nil {
		t.Fatal("accepted missing domain")
	}
	for _, data := range []string{`{"bounds":{},"gaurds":[]}`, `{"bounds":{}}{}`} {
		if err := os.WriteFile(root+"/domain.json", []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
		if _, err := loadDomain(root, "domain.json", ""); err == nil {
			t.Fatal("accepted", data)
		}
	}
}

func TestDomainOracleCLI(t *testing.T) {
	requireLeanForVerify(t)
	t.Chdir("../../testdata/module")
	t.Setenv("GOWORK", "off")
	args := []string{"conform", "-target", "take", "-domain", "verify/TakeDomain.json", "-oracle", "verify/TakeOracle.lean", "-samples", "64", "--json"}
	var buf bytes.Buffer
	if err := run(args, &buf); err != nil {
		t.Fatal(err, buf.String())
	}
	var response struct{ Result []sampleReport }
	if err := json.Unmarshal(buf.Bytes(), &response); err != nil || len(response.Result) != 1 {
		t.Fatal(err, buf.String())
	}
	r := response.Result[0]
	if r.Domain == nil || r.Oracle == nil || r.Status != "passed" || r.Compared != 64 || r.Oracle.Checked != 64 || r.Domain.Truncated || r.Domain.AdmissionSHA256 != r.Oracle.SHA256 || r.Oracle.SHA256 == "" {
		t.Fatal(buf.String())
	}
	buf.Reset()
	if err := run(append(args, "-admit", "verify/TakeAdmission.lean"), &buf); err == nil {
		t.Fatal("accepted conflicting admission predicates")
	}
}
