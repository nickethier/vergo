package main

import (
	"bytes"
	"context"
	"encoding/json"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/core"
)

// prove gives a rule more time than people wait, because CI can be slow.
func (r *provedRule) prove(rule core.Rule) {
	r.proveWithin(context.Background(), 10*time.Minute, rule, func(string) {})
}

func mutableJSON(t *testing.T, action string, args []string, dst any) {
	t.Helper()
	var buf bytes.Buffer
	if err := run(append([]string{action}, args...), &buf); err != nil {
		t.Fatalf("%s: %v %s", action, err, buf.String())
	}
	if err := json.Unmarshal(buf.Bytes(), dst); err != nil {
		t.Fatalf("%s: %v %s", action, err, buf.String())
	}
}
