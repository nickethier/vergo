package main

import (
	"bytes"
	"errors"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func TestRefundExample(t *testing.T) {
	src := exampleDir(t, "rules", "refund")
	readme := readExampleFile(t, src, "README.md")
	rootREADME, err := os.ReadFile("../../README.md")
	if err != nil {
		t.Fatal(err)
	}
	const broken = "RuleCanRefund(paid=1, refunded=1, amount=18446744073709551615)"
	const fix = "refunded <= paid && amount <= paid-refunded"
	if !strings.Contains(readme, broken) || !strings.Contains(string(rootREADME), broken) {
		t.Fatal("the README does not name the counterexample")
	}
	if !strings.Contains(readme, fix) || !strings.Contains(string(rootREADME), fix) {
		t.Fatal("the README does not name the fix")
	}

	fixed := copyExample(t, src)
	t.Chdir(fixed)
	t.Setenv("GOWORK", "off")
	if out, err := exec.Command("go", "test", ".").CombinedOutput(); err != nil {
		t.Fatalf("go test: %v\n%s", err, out)
	}
	var tryOut bytes.Buffer
	if err := run([]string{"try"}, &tryOut); err != nil {
		t.Fatalf("try on the fixed example: %v\n%s", err, &tryOut)
	}
	if !strings.Contains(tryOut.String(), "passed") || !strings.Contains(tryOut.String(), "RuleCanRefund") {
		t.Fatalf("fixed try:\n%s", &tryOut)
	}
	if _, _, err := leanIdentity(); err == nil {
		var verifyOut bytes.Buffer
		if err := run([]string{"verify", "./..."}, &verifyOut); err != nil {
			t.Fatalf("verify on the fixed example: %v\n%s", err, &verifyOut)
		}
		if !strings.Contains(verifyOut.String(), "proved") || !strings.Contains(verifyOut.String(), "RuleCanRefund") {
			t.Fatalf("fixed verify:\n%s", &verifyOut)
		}
	}

	buggy := copyExample(t, src)
	pay := filepath.Join(buggy, "pay.go")
	code, err := os.ReadFile(pay)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(pay, []byte(strings.Replace(string(code), fix, "refunded+amount <= paid", 1)), 0o644); err != nil {
		t.Fatal(err)
	}
	t.Chdir(buggy)
	if out, err := exec.Command("go", "test", ".").CombinedOutput(); err != nil {
		t.Fatalf("buggy tests: %v\n%s", err, out)
	}
	tryOut.Reset()
	err = run([]string{"try"}, &tryOut)
	if err == nil || !strings.Contains(tryOut.String(), broken) {
		t.Fatalf("buggy try: %v\n%s", err, &tryOut)
	}
}

func TestDeadlineExample(t *testing.T) {
	requireQuint(t)
	src := exampleDir(t, "models", "deadline")
	readme := readExampleFile(t, src, "README.md")
	const mismatch = "pending   model false   code true"
	if !strings.Contains(readme, mismatch) || !strings.Contains(readme, "r.Polls >= 2") {
		t.Fatal("the README does not describe the expected failure and the fix")
	}

	root := copyExample(t, src)
	pkg, err := filepath.Abs("../../pkg")
	if err != nil {
		t.Fatal(err)
	}
	mod := strings.Replace(readModuleFile(t, root, "go.mod"), "../../../pkg", pkg, 1)
	writeModuleFile(t, root, "go.mod", mod)
	t.Chdir(root)
	t.Setenv("GOWORK", "off")
	t.Setenv("GOFLAGS", "-mod=mod")

	first := checkReport(t, moduleJSON(t, "verification_failed", "verify"))
	if first.Passed != 1 || findCheck(t, first, "deadline-go").Status != "conformance_failed" {
		t.Fatal(first)
	}
	if _, msg, err := dispatchModule("explain", []string{"deadline-go"}, nil); err != nil || !strings.Contains(msg, mismatch) {
		t.Fatal(msg, err)
	}
	cases, err := filepath.Glob(".vergo/failures/mbt-*.itf.json")
	if err != nil || len(cases) != 1 {
		t.Fatal(cases, err)
	}
	replay := []string{"-target", "deadline-go", cases[0]}
	if _, msg, err := dispatchModule("replay", replay, nil); !errors.Is(err, errDivergence) || !strings.Contains(msg, mismatch) {
		t.Fatal(msg, err)
	}

	const path = "deadline/request.go"
	writeModuleFile(t, root, path, strings.Replace(readModuleFile(t, root, path), "r.Polls > 2", "r.Polls >= 2", 1))
	moduleJSON(t, "", "replay", replay[0], replay[1], replay[2])
	moduleJSON(t, "", "regress", "add", "-target", "deadline-go", "-expect", "itf", cases[0])
	moduleJSON(t, "", "regress", "check", "-target", "deadline-go")
	for _, cmd := range []string{"verify", "status"} {
		if r := checkReport(t, moduleJSON(t, "", cmd)); r.Passed != 2 {
			t.Fatalf("%s: %+v", cmd, r)
		}
	}

	saved := func() []string {
		t.Helper()
		files, err := filepath.Glob("deadline/regressions/case-*.itf.json")
		if err != nil || len(files) == 0 {
			t.Fatal(files, err)
		}
		return files
	}
	before := saved()
	const model = "deadline/deadline.qnt"
	text := readModuleFile(t, root, model)
	update := []string{"update", "-target", "deadline-go"}
	writeModuleFile(t, root, model, "// Another version.\n"+text)
	if _, msg, err := verifyModule(root, nil, false, nil); err == nil || !strings.Contains(msg, "vergo regress update -target deadline-go -test") {
		t.Fatal(msg, err)
	}
	fixed := readModuleFile(t, root, path)
	writeModuleFile(t, root, path, strings.Replace(fixed, "r.Polls >= 2", "r.Polls > 2", 1))
	if _, _, err := dispatchModule("regress", update, nil); !errors.Is(err, errDivergence) {
		t.Fatalf("kept steps that the code fails: %v", err)
	}
	writeModuleFile(t, root, path, fixed)
	writeModuleFile(t, root, model, strings.Replace(text, "not(pending), pending' = true", "pending, pending' = true", 1))
	if _, _, err := dispatchModule("regress", update, nil); err == nil || !strings.Contains(err.Error(), "no longer allows these steps") {
		t.Fatal(err)
	}
	afterRefuse, err := filepath.Glob("deadline/regressions/case-*.itf.json")
	if err != nil || strings.Join(afterRefuse, "\n") != strings.Join(before, "\n") {
		t.Fatalf("a refused update changed %v to %v", before, afterRefuse)
	}
	writeModuleFile(t, root, model, "// Another version.\n"+text)
	moduleJSON(t, "", append([]string{"regress"}, update...)...)
	moduleJSON(t, "", "regress", "check", "-target", "deadline-go")
}

func exampleDir(t *testing.T, parts ...string) string {
	t.Helper()
	dir, err := filepath.Abs(filepath.Join(append([]string{"../..", "examples"}, parts...)...))
	if err != nil {
		t.Fatal(err)
	}
	return dir
}

func readExampleFile(t *testing.T, root, name string) string {
	t.Helper()
	data, err := os.ReadFile(filepath.Join(root, name))
	if err != nil {
		t.Fatal(err)
	}
	return string(data)
}

func copyExample(t *testing.T, src string) string {
	t.Helper()
	dst := t.TempDir()
	err := filepath.Walk(src, func(path string, info os.FileInfo, err error) error {
		if err != nil {
			return err
		}
		rel, err := filepath.Rel(src, path)
		if err != nil {
			return err
		}
		if info.IsDir() && info.Name() == ".vergo" {
			return filepath.SkipDir
		}
		target := filepath.Join(dst, rel)
		if info.IsDir() {
			return os.MkdirAll(target, 0o755)
		}
		in, err := os.Open(path)
		if err != nil {
			return err
		}
		defer in.Close()
		if err := os.MkdirAll(filepath.Dir(target), 0o755); err != nil {
			return err
		}
		out, err := os.OpenFile(target, os.O_CREATE|os.O_WRONLY|os.O_TRUNC, info.Mode())
		if err != nil {
			return err
		}
		_, copyErr := io.Copy(out, in)
		return errors.Join(copyErr, out.Close())
	})
	if err != nil {
		t.Fatal(err)
	}
	return dst
}
