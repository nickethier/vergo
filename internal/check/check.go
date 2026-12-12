// Package check builds a theorem over a generated implementation.
// Contract and proof files are trusted, reviewed code, not sandboxed input.
package check

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"time"

	"github.com/nickethier/vergo/internal/ir"
)

type Contract struct {
	Inputs []string `json:"inputs"`
	Result string   `json:"result"`
	Post   string   `json:"post"`
}

var outRef = regexp.MustCompile(`\bout\b`)
var forbidden = regexp.MustCompile(`(?m)\b(sorry|admit|sorryAx|native_decide|axiom|theorem|def|example|opaque|unsafe|set_option|run_tac|elab|macro|syntax|import|namespace|end)\b|#|/-|--`)

func Decode(data []byte, p *ir.Program) (Contract, error) {
	return DecodeSignature(data, p.Inputs, p.Result)
}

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
	if !outRef.MatchString(c.Post) || strings.ContainsAny(c.Post, "\r\n") || forbidden.MatchString(c.Post) {
		return c, errors.New("expected one Lean proposition referring to out")
	}
	return c, nil
}

// Source binds the postcondition to the generated implementation and to the
// full input domain. A non-nil witness instead requests a concrete refutation.
func Source(model string, c Contract, proof string, witness []uint64) (string, error) {
	var vars, bounds, call string
	if witness != nil && len(witness) != len(c.Inputs) {
		return "", errors.New("wrong input count")
	}
	for i, t := range c.Inputs {
		name := fmt.Sprintf("x%d", i)
		call += " " + name
		bound := "< 18446744073709551616"
		if t == "bool" {
			bound = "≤ 1"
		}
		if witness != nil {
			if t == "bool" && witness[i] > 1 {
				return "", errors.New("boolean inputs must be 0 or 1")
			}
			vars += fmt.Sprintf("let %s : Nat := %d; ", name, witness[i])
		} else {
			vars += fmt.Sprintf(" (%s : Nat)", name)
			bounds += fmt.Sprintf(" (h%d : %s %s)", i, name, bound)
		}
	}
	prop := "let out := implementation" + call + "; (" + c.Post + ")"
	if witness != nil {
		return model + "\ntheorem checked : " + vars + "¬ (" + prop + ") := by decide\n#print axioms checked\n", nil
	}
	body, err := Tactics(proof)
	if err != nil {
		return "", err
	}
	return model + "\nset_option linter.unusedVariables false in\ntheorem checked" + vars + bounds + " : " + prop + " := by\n  " + body + "\n#print axioms checked\n", nil
}

// Tactics indents a reviewed proof fragment inside the generated theorem.
func Tactics(proof string) (string, error) {
	if strings.TrimSpace(proof) == "" || forbidden.MatchString(proof) {
		return "", errors.New("expected a tactic body without placeholders, declarations or commands")
	}
	body := strings.ReplaceAll(strings.TrimSpace(proof), "\n", "\n  ")
	return body, nil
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

// Run checks a fresh source file outside the user's import tree.
func Run(src string) (version, output string, err error) {
	ctx, cancel := context.WithTimeout(context.Background(), 60*time.Second)
	defer cancel()
	dir, err := os.MkdirTemp("", "vergo-*")
	if err != nil {
		return "", "", err
	}
	defer os.RemoveAll(dir)
	if err = os.WriteFile(filepath.Join(dir, "Check.lean"), []byte(src), 0600); err != nil {
		return "", "", err
	}
	run := func(args ...string) (string, error) {
		cmd := exec.CommandContext(ctx, "lean", args...)
		cmd.Dir = dir
		for _, v := range os.Environ() {
			if !strings.HasPrefix(v, "LEAN") && !strings.HasPrefix(v, "ELAN_TOOLCHAIN=") {
				cmd.Env = append(cmd.Env, v)
			}
		}
		cmd.Env = append(cmd.Env, "ELAN_TOOLCHAIN=leanprover/lean4:v4.22.0")
		b, e := cmd.CombinedOutput()
		if ctx.Err() != nil {
			return "", ctx.Err()
		}
		return strings.TrimSpace(string(b)), e
	}
	version, err = run("--version")
	if err != nil {
		return
	}
	if !strings.Contains(version, "version 4.22.0,") {
		return version, "", fmt.Errorf("expected Lean 4.22.0, got %s", version)
	}
	output, err = run("-DwarningAsError=true", "Check.lean")
	if err != nil {
		return version, output, fmt.Errorf("Lean check failed: %w", err)
	}
	return version, output, audit(output)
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
