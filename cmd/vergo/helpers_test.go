package main

import (
	"bytes"
	"context"
	"encoding/json"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/core"
)

// prove gives a rule more time than people wait, because CI runs many proofs at
// once. A false rule that takes three minutes alone can take over ten there.
func (r *provedRule) prove(rule core.Rule) {
	r.proveWithin(context.Background(), 15*time.Minute, rule, func(string) {})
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
