package quint

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestFailureFile(t *testing.T) {
	dir := t.TempDir()
	if _, err := WriteFailure(dir, "../escape", "json", nil); err == nil {
		t.Fatal("accepted traversal")
	}
	path, err := WriteFailure(dir, "mbt", "itf.json", []byte("test"))
	if err != nil {
		t.Fatal(err)
	}
	info, err := os.Stat(path)
	if err != nil || info.Mode().Perm()&0077 != 0 || filepath.Dir(path) != filepath.Join(dir, ".vergo", "failures") || !strings.HasSuffix(path, ".itf.json") {
		t.Fatalf("unexpected failure output %q: %v, %v", path, info, err)
	}
	for _, part := range []string{".vergo", ".vergo/failures"} {
		t.Run(part, func(t *testing.T) {
			d := t.TempDir()
			path := filepath.Join(d, part)
			if err := os.MkdirAll(filepath.Dir(path), 0700); err != nil {
				t.Fatal(err)
			}
			if err := os.Mkdir(filepath.Join(d, "redirect"), 0700); err != nil {
				t.Fatal(err)
			}
			target, err := filepath.Rel(filepath.Dir(path), filepath.Join(d, "redirect"))
			if err != nil {
				t.Fatal(err)
			}
			if err := os.Symlink(target, path); err != nil {
				t.Fatal(err)
			}
			if _, err := WriteFailure(d, "model", "json", nil); err == nil {
				t.Fatal("followed a symlink")
			}
		})
	}
}

func TestModelFailure(t *testing.T) {
	root := t.TempDir()
	const seed = "18446744073709551615"
	f := &ModelFailure{Mode: "sim", MaxSteps: 2, Samples: 6, Seed: seed, ITF: json.RawMessage(`{"#meta":{"format":"ITF","status":"violation"},"states":[{"n":{"#bigint":"18446744073709551615"}}]}`)}
	save := func() (*Counterexample, error) {
		return SaveCounterexample(root, "test's spec.qnt", "tiny", "safe", "abc", "0.35.0", f)
	}
	c, err := save()
	if err != nil {
		t.Fatal(err)
	}
	if c.Step != 0 || !strings.Contains(c.Rerun, `'test'\''s spec.qnt'`) || !strings.Contains(c.Rerun, seed) || !strings.Contains(string(c.State), seed) {
		t.Fatalf("bad reproduction details: %+v", c)
	}
	for _, itf := range []string{
		`{}`,
		`{"#meta":{"format":"ITF","status":"ok"},"states":[{}]}`,
		`{"#meta":{"format":"ITF"},"states":[]}`,
		`{"#meta":{"format":"ITF"},"states":[null]}`,
		`{"#meta":{"format":"ITF"},"states":[{},{},{},{}]}`,
	} {
		f.ITF = json.RawMessage(itf)
		if _, err := save(); err == nil {
			t.Errorf("accepted bad ITF %s", itf)
		}
	}
}

func TestUnsupportedVersion(t *testing.T) {
	for _, v := range []string{"0.34.0", "new 0.35.0", "0.35.0-preview", "0.35.0\n0.35.1"} {
		bin := writeFile(t, filepath.Join(t.TempDir(), "quint"), "#!/bin/sh\necho '"+v+"'\n", 0700)
		if _, err := (&Runner{Bin: bin}).Version(t.Context()); err == nil {
			t.Errorf("accepted %q", v)
		}
	}
}
