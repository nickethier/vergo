package main

import (
	"archive/tar"
	"bytes"
	"compress/gzip"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"net/http/httptest"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/install"
	"github.com/nickethier/vergo/internal/quint/release"
	"github.com/nickethier/vergo/pkg/shared/quint"
)

// quintFixture extends setupFixture with small releases of Quint and goint.
// quints counts the downloads, which are two files for Quint and one for goint.
func quintFixture(t *testing.T, input string) (messages *bytes.Buffer, leans, quints *int, dir string) {
	t.Helper()
	messages, leans = setupFixture(t, input)
	t.Setenv("VERGO_QUINT_BIN", "")
	if path, err := exec.LookPath("quint"); err == nil {
		t.Skipf("Quint is at %s", path)
	}
	t.Setenv("VERGO_GOINT_BIN", "")
	if path, err := exec.LookPath("goint"); err == nil {
		t.Skipf("goint is at %s", path)
	}
	pack := func(name, script string) []byte {
		var archive bytes.Buffer
		z := gzip.NewWriter(&archive)
		w := tar.NewWriter(z)
		if err := w.WriteHeader(&tar.Header{Name: name, Typeflag: tar.TypeReg, Mode: 0755, Size: int64(len(script))}); err != nil {
			t.Fatal(err)
		}
		if _, err := io.WriteString(w, script); err != nil {
			t.Fatal(err)
		}
		if err := w.Close(); err != nil {
			t.Fatal(err)
		}
		if err := z.Close(); err != nil {
			t.Fatal(err)
		}
		return archive.Bytes()
	}
	quints = new(int)
	file := func(data []byte) install.File {
		server := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, _ *http.Request) {
			*quints++
			w.Write(data)
		}))
		t.Cleanup(server.Close)
		return install.File{URL: server.URL, Size: int64(len(data)), SHA256: fmt.Sprintf("%x", sha256.Sum256(data))}
	}
	old, oldGoint := quintRelease, gointRelease
	t.Cleanup(func() { quintRelease, gointRelease = old, oldGoint })
	r := release.Release{CLI: file([]byte("#!/bin/sh\necho 0.35.0\n")), Evaluator: file(pack("quint_evaluator", "#!/bin/sh\n")), Unpacked: 137e6}
	quintRelease = func(string) (release.Release, bool) { return r, true }
	g := release.Goint{File: file(pack("goint", "#!/bin/sh\necho goint 0.4.0\n")), Unpacked: 7e6}
	gointRelease = func(string) (release.Goint, bool) { return g, true }
	dir, err := quint.Bundled()
	if err != nil {
		t.Fatal(err)
	}
	return messages, leans, quints, dir
}

var quintOnly = []string{"setup", "-yes", "-quint", "-lean=false", "-guide=false"}

func TestSetupQuint(t *testing.T) {
	messages, leans, quints, dir := quintFixture(t, "y\n")
	if err := os.Remove("go.mod"); err != nil { // No module is needed.
		t.Fatal(err)
	}
	var out bytes.Buffer
	if err := run([]string{"setup", "-quint", "-lean=false", "-guide=false"}, &out); err != nil {
		t.Fatal(err, messages)
	}
	plan, _, asked := strings.Cut(messages.String(), "Go ahead?")
	for _, part := range []string{"Install Quint 0.35.0", "Into      " + dir + " (137 MB on disk)", "SHA-256", "PATH and ~/.quint do not change", "Install goint 0.4.0", "(7 MB on disk)"} {
		if !asked || !strings.Contains(plan, part) {
			t.Errorf("the plan lacks %q:\n%s", part, messages)
		}
	}
	if !strings.Contains(out.String(), "Installed Quint 0.35.0 in "+dir) || !strings.Contains(out.String(), "Installed goint 0.4.0 in ") || !strings.Contains(out.String(), "examples/models/deadline") || strings.Contains(out.String(), "Lean") {
		t.Errorf("unexpected result:\n%s", &out)
	}
	if files, _ := os.ReadDir("."); len(files) != 0 || *leans != 0 || *quints != 3 {
		t.Errorf("files %v, %d Lean and %d Quint downloads", files, *leans, *quints)
	}
	if r, err := quint.Resolve(); err != nil || r.Bin != quint.BundledRunner(dir).Bin {
		t.Error("Vergo does not find the Quint it installed:", r, err)
	}
	gointDir, err := quint.BundledGoint()
	if err != nil {
		t.Fatal(err)
	}
	if g, err := quint.ResolveGoint(); err != nil || g.Bin != quint.BundledGointRunner(gointDir).Bin {
		t.Error("Vergo does not find the goint it installed:", g, err)
	}

	// Running it again has nothing to do.
	messages.Reset()
	var report setupReport
	if err := json.Unmarshal(moduleJSON(t, "", quintOnly...), &report); err != nil {
		t.Fatal(err)
	}
	if report.Goint == nil || report.Goint.Status != "present" || report.Quint == nil || report.Quint.Status != "present" || report.Quint.Version != "0.35.0" || report.Lean != nil || messages.Len() != 0 || *quints != 3 {
		t.Errorf("the second run was not idle: %+v\n%s", report.Quint, messages)
	}

	// A broken install is reported, and not removed.
	goint := quint.BundledGointRunner(gointDir).Bin
	if err := os.Rename(goint, goint+".old"); err != nil {
		t.Fatal(err)
	}
	moduleJSON(t, "goint_install_failed", quintOnly...)
	if err := os.Rename(goint+".old", goint); err != nil {
		t.Fatal(err)
	}
	if err := os.Remove(quint.Evaluator(dir)); err != nil {
		t.Fatal(err)
	}
	moduleJSON(t, "quint_install_failed", quintOnly...)
	if *quints != 3 {
		t.Error("downloaded over a broken install")
	}
}

func TestSetupQuintIsOptIn(t *testing.T) {
	messages, leans, quints, dir := quintFixture(t, "")
	var report map[string]any
	if err := json.Unmarshal(moduleJSON(t, "", "setup", "-yes"), &report); err != nil {
		t.Fatal(err)
	}
	if _, err := os.Stat(dir); !os.IsNotExist(err) || report["quint"] != nil || *leans != 1 || *quints != 0 || strings.Contains(messages.String(), "Install Quint") {
		t.Errorf("setup installed Quint: %v %v\n%s", err, report, messages)
	}
	moduleJSON(t, "confirmation_required", "setup", "-quint")
	if *quints != 0 {
		t.Error("downloaded without consent")
	}
	if err := os.RemoveAll(os.Getenv("VERGO_HOME")); err != nil {
		t.Fatal(err)
	}
	raw := string(moduleJSON(t, "", "setup", "-yes", "-quint"))
	if *leans != 2 || *quints != 3 || strings.Count(raw, `"status":"installed"`) != 3 {
		t.Errorf("%d Lean and %d Quint downloads: %s", *leans, *quints, raw)
	}
	t.Setenv("VERGO_HOME", t.TempDir())
	quintRelease = func(string) (release.Release, bool) { return release.Release{}, false }
	if err := run(quintOnly, io.Discard); err == nil || !strings.Contains(err.Error(), "npm install -g @informalsystems/quint@0.35.0") {
		t.Error(err)
	}
	moduleJSON(t, "unsupported_platform", quintOnly...)
}

func TestSetupKeepsYourQuint(t *testing.T) {
	messages, _, quints, dir := quintFixture(t, "")
	bin := t.TempDir()
	mine := filepath.Join(bin, "quint")
	t.Setenv("PATH", bin+string(filepath.ListSeparator)+os.Getenv("PATH"))
	write := func(version string) {
		t.Helper()
		if err := os.WriteFile(mine, []byte("#!/bin/sh\necho "+version+"\n"), 0755); err != nil {
			t.Fatal(err)
		}
	}
	setup := func() (report setupReport) {
		t.Helper()
		if err := json.Unmarshal(moduleJSON(t, "", quintOnly...), &report); err != nil {
			t.Fatal(err)
		}
		return report
	}
	write("0.35.2")
	if r := setup(); r.Quint.Status != "present" || r.Quint.Path != mine || r.Quint.Version != "0.35.2" || *quints != 1 {
		t.Fatalf("%+v, %d downloads", r.Quint, *quints)
	}
	// Vergo still runs the other version from PATH, so setup says how to change that.
	write("0.30.0")
	for _, status := range []string{"installed", "present"} {
		r := setup()
		if r.Quint.Status != status || len(r.Notes) != 1 || !strings.Contains(r.Notes[0], "VERGO_QUINT_BIN="+dir) || !strings.Contains(r.Notes[0], mine) {
			t.Fatalf("%s: %+v %q", status, r.Quint, r.Notes)
		}
	}
	if r, err := quint.Resolve(); err != nil || r.Bin != mine || !strings.Contains(messages.String(), "0.30.0") {
		t.Fatal(r, err, messages)
	}
	t.Setenv("VERGO_QUINT_BIN", filepath.Join(bin, "missing"))
	moduleJSON(t, "quint_install_failed", quintOnly...)
	t.Setenv("VERGO_QUINT_BIN", quint.BundledRunner(dir).Bin)
	if r := setup(); r.Quint.Status != "present" || r.Quint.Path != quint.BundledRunner(dir).Bin || len(r.Notes) != 0 {
		t.Fatalf("%+v %q", r.Quint, r.Notes)
	}
}

func TestDoctorExplainsQuint(t *testing.T) {
	quintFixture(t, "")
	t.Setenv("GOWORK", "off")
	doctor := func() string {
		t.Helper()
		var out bytes.Buffer
		if err := run([]string{"doctor"}, &out); err != nil {
			t.Fatal(err)
		}
		return out.String()
	}
	out := doctor()
	for _, part := range []string{"Quint    unavailable. Only tests of Go code against a Quint model need it. Run vergo setup -quint", "goint    unavailable. Only the bounded check and temporal checks", "Java 21 ", "bmc_backend: apalache"} {
		if !strings.Contains(out, part) {
			t.Errorf("doctor lacks %q:\n%s", part, out)
		}
	}
	if err := run(quintOnly, io.Discard); err != nil {
		t.Fatal(err)
	}
	if out := doctor(); !strings.Contains(out, "Quint    0.35.0\ngoint    0.4.0\n") {
		t.Error(out)
	}
	bin := filepath.Join(t.TempDir(), "old-quint")
	if err := os.WriteFile(bin, []byte("#!/bin/sh\necho 0.30.0\n"), 0755); err != nil {
		t.Fatal(err)
	}
	t.Setenv("VERGO_QUINT_BIN", bin)
	if out := doctor(); !strings.Contains(out, bin+" does not work") || !strings.Contains(out, "0.30.0") {
		t.Error(out)
	}
}
