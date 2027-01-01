// Package check verifies Lean modules and reads compatibility contracts.
// Contract and proof files are trusted, reviewed code, not sandboxed input.
package check

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

type Contract struct {
	Inputs []string `json:"inputs"`
	Result string   `json:"result"`
	Post   string   `json:"post"`
}

// This is a shape check on legacy JSON postconditions only. Proof files and
// complete Lean contract modules are elaborated by Lean without text filters.
var outRef = regexp.MustCompile(`\bout\b`)

// DecodeSignature binds contracts to either a scalar or a loop signature.
func DecodeSignature(data []byte, inputs []string, result string) (Contract, error) {
	var c Contract
	// Reject repeated or differently cased keys instead of silently overriding a reviewed field.
	keys := json.NewDecoder(bytes.NewReader(data))
	start, e := keys.Token()
	if e != nil || start != json.Delim('{') {
		return c, errors.New("expected a contract object")
	}
	seen := map[string]bool{}
	for keys.More() {
		token, e := keys.Token()
		k, ok := token.(string)
		if e != nil || !ok || seen[k] || (k != "inputs" && k != "result" && k != "post") {
			return c, fmt.Errorf("unexpected or repeated contract field %q", k)
		}
		seen[k] = true
		var raw json.RawMessage
		if e = keys.Decode(&raw); e != nil {
			return c, e
		}
	}
	d := json.NewDecoder(bytes.NewReader(data))
	d.DisallowUnknownFields()
	if err := d.Decode(&c); err != nil {
		return c, err
	}
	if d.Decode(new(any)) != io.EOF {
		return c, errors.New("unexpected trailing contract data")
	}
	if c.Inputs == nil || !slices.Equal(c.Inputs, inputs) || c.Result != result {
		return c, errors.New("contract signature does not match implementation")
	}
	if !outRef.MatchString(c.Post) || strings.ContainsAny(c.Post, "\r\n") {
		return c, errors.New("expected one Lean proposition referring to out")
	}
	return c, nil
}

func audit(output string) error {
	line := strings.TrimSpace(output)
	if line == "'checked' does not depend on any axioms" {
		return nil
	}
	names, ok := strings.CutPrefix(line, "'checked' depends on axioms: [")
	if !ok || !strings.HasSuffix(names, "]") {
		return fmt.Errorf("unexpected Lean output: %s", line)
	}
	for _, name := range strings.Split(strings.TrimSuffix(names, "]"), ", ") {
		switch name {
		case "propext", "Classical.choice", "Quot.sound":
		default:
			return fmt.Errorf("unapproved axiom %q", name)
		}
	}
	return nil
}

// Run checks a self-contained Lean source unit with the same isolated
// compiler and final axiom audit as a multi-module project.
func Run(src string) (version, output string, err error) {
	return RunModules([]Module{{Name: "Audit", Source: src}})
}

func Inputs(s string) ([]uint64, error) {
	var a = []uint64{}
	if s == "" {
		return a, nil
	}
	for _, item := range strings.Split(s, ",") {
		v, err := strconv.ParseUint(strings.TrimSpace(item), 10, 64)
		if err != nil {
			return nil, err
		}
		a = append(a, v)
	}
	return a, nil
}

// AuditChecked applies the production axiom policy to #print axioms checked.
// The caller must establish the exact theorem and provenance separately.
func AuditChecked(output string) error { return audit(output) }
