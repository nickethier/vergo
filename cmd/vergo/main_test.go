package main

import (
	"bytes"
	"encoding/json"
	"os"
	"os/exec"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/testutil"
)

const dir = "../../examples/scalars"

func TestCLI(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean 4.22.0 required")
	}
	for _, tc := range []struct{ fn, spec, input, status string }{
		{"Fits", "Fits", "", "model_proved"},
		{"FitsRewrite", "Fits", "", "model_proved"},
		{"Grant", "Grant", "", "model_proved"},
		{"Quot", "Quot", "", "model_proved"},
		{"FitsWrap", "Fits", "", "unknown"},
		{"FitsWrap", "Fits", "100,90,18446744073709551615", "model_refuted"},
		{"Fits", "Fits", "100,90,18446744073709551615", "unknown"},
	} {
		t.Run(tc.fn+"_"+tc.status, func(t *testing.T) {
			args := []string{"check", "-pkg", dir, "-func", tc.fn, "-contract", dir + "/" + tc.spec + ".json"}
			if tc.input != "" {
				args[0] = "witness"
				args = append(args, "-input", tc.input)
			} else {
				args = append(args, "-proof", dir+"/"+tc.spec+".proof")
			}
			var buf bytes.Buffer
			err := run(args, &buf)
			var r struct {
				Status, Diagnostics string
				Build               struct{ Digest string }
			}
			if e := json.Unmarshal(buf.Bytes(), &r); e != nil || r.Status != tc.status || len(r.Build.Digest) != 64 || r.Diagnostics == "" || (err != nil) != (tc.status == "unknown") {
				t.Fatalf("%v %v %s", e, err, buf.String())
			}
		})
	}
}
func TestChangeReplay(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean 4.22.0 required")
	}
	t.Chdir(t.TempDir())
	t.Setenv("GOWORK", "off")
	write := func(path, txt string) {
		t.Helper()
		if e := os.WriteFile(path, []byte(txt), 0600); e != nil {
			t.Fatal(e)
		}
	}
	write("go.mod", testutil.GoMod("test.local/vergo"))
	write("goal.json", `{"inputs":["uint64","uint64"],"result":"uint64","post":"out = .number (max x0 x1)"}`)
	write("proof", "simp [implementation]; split <;> simp_all <;> omega")
	seen := map[string]bool{}
	for _, body := range []string{"if left > right { return left }; return right", "if left <= right {return right}; return left", "if left < right {return left}; return right", "for left < right {left++}; return left"} {
		write("input.go", "package sample\nfunc Larger(left,right uint64) uint64 {"+body+"}\n")
		var buf bytes.Buffer
		err := run([]string{"check", "-func", "Larger", "-contract", "goal.json", "-proof", "proof"}, &buf)
		var r struct {
			Status string
			Build  struct{ Digest string }
		}
		if e := json.Unmarshal(buf.Bytes(), &r); e != nil || seen[r.Build.Digest] {
			t.Fatalf("stale or invalid evidence %s", buf.String())
		}
		seen[r.Build.Digest] = true
		want := "model_proved"
		if strings.HasPrefix(body, "if left < ") {
			want = "unknown"
		} else if strings.HasPrefix(body, "for") {
			want = "unsupported"
		}
		if r.Status != want || (err == nil) != (want == "model_proved") {
			t.Fatalf("%s: %v %s", body, err, buf.String())
		}
	}
}
func TestExtractEmit(t *testing.T) {
	for _, a := range []string{"extract", "emit"} {
		var x, y bytes.Buffer
		for _, w := range []*bytes.Buffer{&x, &y} {
			if e := run([]string{a, "-pkg", dir, "-func", "Grant"}, w); e != nil {
				t.Fatal(e)
			}
		}
		if x.Len() == 0 || x.String() != y.String() {
			t.Fatal("non-deterministic", a)
		}
	}
}
