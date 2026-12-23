package conform

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"time"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/lean"
)

// RunLean executes one batch against the same auto model as a custom Lean
// contract. The digest covers only the exact Model source, never the driver.
// Fuel applies to fuel-step models. A timeout is a runner error, not exhaustion.
// Both supported panic encodings erase the payload, so Fault stays empty.
// Run only trusted code in an isolated job, as with proof checking.
func RunLean(ctx context.Context, plan Plan, p *core.Program, cases []Case, fuel uint64) ([]Observation, string, error) {
	return RunLeanChecked(ctx, plan, p, cases, fuel, nil)
}

// RunLeanChecked lets replay reject a different model before starting Lean.
// The check sees the digest of the exact bytes passed to the driver.
func RunLeanChecked(ctx context.Context, plan Plan, p *core.Program, cases []Case, fuel uint64, check func(string) error) ([]Observation, string, error) {
	if err := plan.ValidateProgram(p); err != nil {
		return nil, "", err
	}
	if len(cases) == 0 {
		return nil, "", fmt.Errorf("empty Lean batch")
	}
	if err := plan.ValidateCases(cases); err != nil {
		return nil, "", err
	}
	model, abi, err := core.RenderWithInterface(p, "auto")
	if err != nil {
		return nil, "", err
	}
	digest := fmt.Sprintf("%x", sha256.Sum256([]byte(model)))
	if check != nil {
		if err := check(digest); err != nil {
			return nil, digest, err
		}
	}
	driver, err := leanDriver(abi, fuel)
	if err != nil {
		return nil, digest, err
	}
	out, err := executeLean(ctx, plan, model, driver, cases)
	return out, digest, err
}

// Use typed binders and record projections from the renderer. Inputs travel
// via stdin only. No case data, including the ID, is emitted as Lean syntax.
func leanDriver(abi core.RenderInterface, fuel uint64) (string, error) {
	names, args, bindings, err := leanBindings(abi, fuel)
	if err != nil {
		return "", err
	}
	var body strings.Builder
	body.WriteString(bindings)
	var results, values []string
	for i, r := range abi.Results {
		name := fmt.Sprintf("r%d", i)
		results = append(results, name)
		if len(r.Fields) == 0 {
			values = append(values, leanOutput(name, r))
			continue
		}
		for _, f := range r.Fields {
			values = append(values, leanOutput(name+"."+f.Name, f.Value))
		}
	}
	call := "implementation " + strings.Join(args, " ")
	done := "return [" + strings.Join(append([]string{`"returned"`}, values...), ", ") + "]"
	pattern := strings.Join(results, ", ")
	if len(results) != 1 {
		pattern = "(" + pattern + ")"
	}
	switch abi.Adapter {
	case "direct":
		fmt.Fprintf(&body, "  let %s := %s\n  %s\n", pattern, call, done)
	case "panic-outcome", core.MemoryOutcomeAdapter:
		fmt.Fprintf(&body, "  match %s with\n  | .done %s => %s\n  | .panic .. => return [\"panic\"]\n", call, pattern, done)
	case "fuel-step":
		fmt.Fprintf(&body, `  match %s with
  | .done %s => %s
  | .panic => return ["panic"]
  | .invalid => return ["rejected"]
  | .exhausted => return ["exhausted"]
  | .next .. => none
`, call, strings.Join(results, " "), done)
	default:
		return "", fmt.Errorf("unsupported Lean conformance adapter %q", abi.Adapter)
	}
	return fmt.Sprintf(`import Model
import Lean.Data.Json

def observeCase (xs : List String) : Option (List String) := do
  let [%s] := xs | none
%s
`, strings.Join(names, ", "), body.String()) + leanBatchMain, nil
}

const leanBatchMain = `def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let json ← IO.ofExcept (Lean.Json.parse line)
    let row : List String ← IO.ofExcept (Lean.fromJson? json)
    let id :: xs := row | throw (IO.userError "missing case ID")
    let some output := observeCase xs | throw (IO.userError "invalid case")
    IO.println (Lean.toJson (id :: output)).compress
`

func leanOutput(name string, v core.RenderValue) string {
	if strings.HasPrefix(v.LeanType, "BitVec ") {
		name += ".toNat"
	}
	return "toString " + name
}

func executeLean(ctx context.Context, plan Plan, model, driver string, cases []Case) ([]Observation, error) {
	var in bytes.Buffer
	enc := json.NewEncoder(&in)
	for _, c := range cases {
		if err := enc.Encode(append([]string{c.ID}, c.Inputs...)); err != nil {
			return nil, err
		}
	}
	data, err := runLeanBatch(ctx, model, driver, &in)
	if err != nil {
		return nil, err
	}
	return decodeLean(plan, cases, data)
}

func runLeanBatch(ctx context.Context, model, driver string, stdin io.Reader) ([]byte, error) {
	dir, err := os.MkdirTemp("", "vergo-conform-lean-*")
	if err != nil {
		return nil, err
	}
	defer os.RemoveAll(dir)
	ctx, cancel := context.WithTimeout(ctx, 4*time.Minute)
	defer cancel()
	cmd, err := prepareLean(ctx, dir, model, driver)
	if err != nil {
		return nil, err
	}
	cmd.Stdin = stdin
	return leanOutputBytes(ctx, cmd)
}

// prepareLean builds a model in the caller's temporary directory and
// returns an unstarted driver. Callers own cancellation, I/O and cleanup.
func prepareLean(ctx context.Context, dir, model, driver string) (*exec.Cmd, error) {
	for file, src := range map[string]string{"Model.lean": model, "Driver.lean": driver} {
		if err := os.WriteFile(filepath.Join(dir, file), []byte(src), 0600); err != nil {
			return nil, err
		}
	}
	command := func(args ...string) *exec.Cmd {
		cmd := exec.CommandContext(ctx, lean.Command(), args...)
		cmd.Dir = dir
		cmd.WaitDelay = time.Second
		cmd.Env = []string{"LEAN_PATH=.", "ELAN_TOOLCHAIN=leanprover/lean4:v4.22.0"}
		for _, e := range os.Environ() {
			if !strings.HasPrefix(e, "LEAN") && !strings.HasPrefix(e, "ELAN_TOOLCHAIN=") && !strings.HasPrefix(e, "PWD=") {
				cmd.Env = append(cmd.Env, e)
			}
		}
		return cmd
	}
	ver, err := leanOutputBytes(ctx, command("--version"))
	if err != nil {
		return nil, err
	}
	if !bytes.Contains(ver, []byte("version 4.22.0,")) {
		return nil, fmt.Errorf("expected Lean 4.22.0, got %s", ver)
	}
	if _, err := leanOutputBytes(ctx, command("-DwarningAsError=true", "-o", "Model.olean", "Model.lean")); err != nil {
		return nil, err
	}
	return command("-DwarningAsError=true", "--run", "Driver.lean"), nil
}

func leanOutputBytes(ctx context.Context, cmd *exec.Cmd) ([]byte, error) {
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	data, err := cmd.Output()
	if ctx.Err() != nil {
		return nil, ctx.Err()
	}
	if err != nil {
		return nil, fmt.Errorf("lean %v: %w: %.2000s %.2000s", cmd.Args[1:], err, stderr.String(), data)
	}
	return data, nil
}

func decodeLean(plan Plan, cases []Case, data []byte) ([]Observation, error) {
	d := json.NewDecoder(bytes.NewReader(data))
	out := make([]Observation, len(cases))
	for i, c := range cases {
		var row []string
		if err := d.Decode(&row); err != nil {
			return nil, fmt.Errorf("Lean case %q: %w", c.ID, err)
		}
		if len(row) < 2 || row[0] != c.ID {
			return nil, fmt.Errorf("expected Lean case %q", c.ID)
		}
		o := Observation{Version: Version, ID: c.ID}
		if row[1] != "returned" && len(row) != 2 {
			return nil, fmt.Errorf("unexpected Lean failure values for %q", c.ID)
		}
		switch row[1] {
		case "returned":
			if len(row) != 2+len(plan.Results)+len(plan.PostState) {
				return nil, fmt.Errorf("wrong Lean result count for %q", c.ID)
			}
			o.Status = core.Returned
			o.Results = row[2 : 2+len(plan.Results) : 2+len(plan.Results)]
			o.PostState = row[2+len(plan.Results):]
		case "panic":
			o.Status = core.Panicked
		case "rejected":
			o.Status = core.Rejected
		case "exhausted":
			o.Status = core.Exhausted
		default:
			return nil, fmt.Errorf("unexpected Lean status %q", row[1])
		}
		if err := plan.ValidateObservation(o); err != nil {
			return nil, err
		}
		out[i] = o
	}
	if d.Decode(new(any)) != io.EOF {
		return nil, fmt.Errorf("unexpected trailing Lean output")
	}
	return out, nil
}

func leanBindings(abi core.RenderInterface, fuel uint64) (names, args []string, bindings string, err error) {
	var body strings.Builder
	for _, b := range abi.Binders {
		if b.Padding {
			if abi.Adapter != "fuel-step" || b.Name != "fuel" {
				return nil, nil, "", fmt.Errorf("unsupported Lean padding %q", b.Name)
			}
			args = append(args, fmt.Sprint(fuel))
			continue
		}
		fields := b.Value.Fields
		if len(fields) == 0 {
			fields = []core.RenderBinder{b}
		}
		var parts []string
		for _, field := range fields {
			i := len(names)
			name := fmt.Sprintf("s%d", i)
			value := fmt.Sprintf("v%d", i)
			names = append(names, name)
			parts = append(parts, value)
			t := field.Value.LeanType
			switch {
			case t == "Bool":
				fmt.Fprintf(&body, "  let %s := %s == \"true\"\n", value, name)
			case t == "Nat" || t == "Int":
				if t == "Nat" && field.Value.Signed {
					return nil, nil, "", fmt.Errorf("signed Lean input represented as Nat")
				}
				fmt.Fprintf(&body, "  let %s ← %s.to%s?\n", value, name, t)
			case strings.HasPrefix(t, "BitVec "):
				fmt.Fprintf(&body, "  let %s := BitVec.ofNat %d (← %s.toNat?)\n", value, field.Value.Width, name)
			default:
				return nil, nil, "", fmt.Errorf("unsupported Lean input %q", t)
			}
		}
		arg := parts[0]
		if len(b.Value.Fields) > 0 {
			arg = "⟨" + strings.Join(parts, ", ") + "⟩"
		}
		args = append(args, arg)
	}
	return names, args, body.String(), nil
}
