package main

import (
	"bufio"
	"bytes"
	"encoding/json"
	"io"
	"strings"
	"testing"

	bench "github.com/nickethier/vergo/internal/proofbench"
)

type sink struct{ io.Writer }

func (sink) Close() error { return nil }

func TestOutcomePolicy(t *testing.T) {
	for _, tc := range []struct {
		name, expected, mode, status, detail string
		pass                                 bool
	}{
		{"proof", "proved", "direct", "checked", "", true},
		{"compare", "broken", "compare", "equal", "", true},
		{"negative", "broken", "text", "unproved", "The prover found a counterexample, consider the following assignment:", true},
		{"false acceptance", "broken", "direct", "checked", "", false},
		{"unsupported", "proved", "direct", "unproved", "unsupported", false},
		{"timeout is not a witness", "broken", "text", "unproved", "The SAT solver timed out", false},
		{"backend error", "broken", "direct", "error", "failed", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			response, err := json.Marshal(bench.Response{Status: tc.status, Detail: tc.detail})
			if err != nil {
				t.Fatal(err)
			}
			var record bytes.Buffer
			w := worker{in: sink{io.Discard}, out: bufio.NewReader(strings.NewReader(string(response) + "\n"))}
			c := workload{caseInfo: bench.Case{Name: "test", Expected: tc.expected}}
			err = measure(json.NewEncoder(&record), &w, c, tc.mode, "persistent", 1, 0)
			if (err == nil) != tc.pass {
				t.Fatalf("unexpected result: %v", err)
			}
			var got sample
			if err := json.Unmarshal(record.Bytes(), &got); err != nil || got.Status != tc.status || got.Mode != tc.mode {
				t.Fatalf("missing observation %s: %v", record.String(), err)
			}
		})
	}
}
