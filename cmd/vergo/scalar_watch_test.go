package main

import (
	"bytes"
	"encoding/json"
	"os"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/scalar"
	"github.com/nickethier/vergo/internal/testutil"
)

func TestScalarWatch(t *testing.T) {
	t.Setenv("GOWORK", "off")
	t.Chdir(t.TempDir())
	for name, body := range map[string]string{"go.mod": testutil.GoMod("example.org/watch"), "a_test.go": "package watch\nfunc RuleX(x uint8)bool{return x==x}"} {
		if err := os.WriteFile(name, []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	var b bytes.Buffer
	args := []string{"-policy", "native", "-cache", t.TempDir()}
	if err := watchScalar(args, strings.NewReader("check\nbad\ncheck\n"), &b); err != nil {
		t.Fatal(err, b.String())
	}
	dec := json.NewDecoder(&b)
	var first []byte
	for i := 0; i < 3; i++ {
		var v struct {
			Status string
			Result scalar.Result
		}
		if err := dec.Decode(&v); err != nil {
			t.Fatal(err)
		}
		if i == 1 {
			if v.Status != "error" || v.Result.Receipt != nil {
				t.Fatal(v)
			}
			continue
		}
		if v.Status != "ok" || v.Result.AnalysisReused != (i == 2) {
			t.Fatal(v)
		}
		raw, err := v.Result.Bytes()
		if err != nil {
			t.Fatal(err)
		}
		if i == 0 {
			first = raw
		} else if !bytes.Equal(first, raw) {
			t.Fatal("analysis changed receipt")
		}
	}
	if err := watchScalar(append(args, "-confirm-go"), strings.NewReader("check\n"), &b); err == nil {
		t.Fatal("unexpected execution mode")
	}
}
