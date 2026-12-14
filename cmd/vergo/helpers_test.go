package main

import (
	"bytes"
	"encoding/json"
	"testing"
)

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
