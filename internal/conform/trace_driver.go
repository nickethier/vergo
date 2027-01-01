package conform

import (
	"bufio"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"strings"
	"time"

	"github.com/nickethier/vergo/internal/core"
)

// Each request contains only a case ID, a method and that runner's own
// current value state followed by the payload. No expectations cross over.
func machineLeanDriver(plans []Plan, abis []core.RenderInterface) (string, error) {
	var b, arms strings.Builder
	b.WriteString("import Model\nimport Lean.Data.Json\nopen Machine\n")
	for i, abi := range abis {
		names, args, bindings, err := leanBindings(abi, 0)
		if err != nil {
			return "", err
		}
		_, method, _ := strings.Cut(plans[i].Function, ".")
		var output []string
		for _, field := range abi.Results[0].Fields {
			output = append(output, leanOutput("next."+field.Name, field.Value))
		}
		fmt.Fprintf(&b, `
def transition%d (xs : List String) : Option (List String) := do
  let [%s] := xs | none
%s  let (next, flag) := Machine.dispatch %s (.on_%s %s)
  return ["returned", %s] ++ flag.toList.map toString
`, i, strings.Join(names, ", "), bindings, args[0], method, strings.Join(args[1:], " "), strings.Join(output, ", "))
		fmt.Fprintf(&arms, "  | %q => transition%d xs\n", plans[i].Function, i)
	}
	fmt.Fprintf(&b, `
def transition (method : String) (xs : List String) : Option (List String) :=
  match method with
%s  | _ => none

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let json ← IO.ofExcept (Lean.Json.parse line)
    let row : List String ← IO.ofExcept (Lean.fromJson? json)
    let id :: method :: xs := row | throw (IO.userError "missing event")
    let some observation := transition method xs | throw (IO.userError "invalid event")
    output.putStrLn (Lean.toJson (id :: observation)).compress
    output.flush
`, arms.String())
	return b.String(), nil
}

func machineNativeDriver(pkg string, plans []Plan, roots []*core.Program) (string, error) {
	var b strings.Builder
	fmt.Fprintf(&b, `package %s
import ("encoding/json"; "os"; "testing"; "fmt"; "strings"; "runtime"; "io")
type vergoInput struct { ID string; Inputs []string }
type vergoOutput struct{ Version int; ID string; Status int; Results, PostState []string; Fault string }
func TestVergoConformance(t *testing.T){
 fmt.Print("\nvergo-trace-ready\n")
 in,out:=json.NewDecoder(os.Stdin),json.NewEncoder(os.Stdout)
 os.Stdout=os.Stderr
 for {
 var row []string
 if err:=in.Decode(&row);err==io.EOF{return}else if err!=nil{t.Fatal(err)}
 x:=vergoInput{row[0],row[2:]}
 var result vergoOutput
 switch row[1] {
`, pkg)
	for i, p := range plans {
		fmt.Fprintf(&b, "case %q: result=vergoInvoke%d(t,x)\n", p.Function, i)
	}
	b.WriteString("default:t.Fatal(\"invalid event\")\n}\nif err:=out.Encode(result);err!=nil{t.Fatal(err)}\n}\n}\n")
	for i, p := range plans {
		if err := nativeInvoke(&b, fmt.Sprintf("vergoInvoke%d", i), p, roots[i]); err != nil {
			return "", err
		}
	}
	return b.String(), nil
}

// Keep one process per backend for the whole run. A strict request/reply
// protocol lets us stop before sending any step beyond the first divergence.
type stepRunner func(Plan, Case) (Observation, error)

// Keep a bounded diagnostic prefix even for noisy programs.
type traceLog struct{ strings.Builder }

func (l *traceLog) Write(p []byte) (int, error) {
	if left := 1500 - l.Len(); left > 0 {
		l.Builder.Write(p[:min(left, len(p))])
	}
	return len(p), nil
}

func withStepRunner(cmd *exec.Cmd, lean bool, run func(stepRunner) error) error {
	return withTraceIO(cmd, lean, func(enc *json.Encoder, reader *bufio.Reader) error {
		return run(func(p Plan, c Case) (Observation, error) {
			var o Observation
			if err := p.ValidateCase(c); err != nil {
				return o, err
			}
			if err := enc.Encode(append([]string{c.ID, p.Function}, c.Inputs...)); err != nil {
				return o, err
			}
			line, err := reader.ReadBytes('\n')
			if err != nil {
				return o, fmt.Errorf("reading trace response: %w", err)
			}
			if lean {
				rows, err := decodeLean(p, []Case{c}, line)
				if err != nil {
					return o, fmt.Errorf("%w: %.500s", err, line)
				}
				return rows[0], nil
			}
			if err := json.Unmarshal(line, &o); err != nil {
				return o, err
			}
			if o.ID != c.ID {
				return o, fmt.Errorf("expected native ID %q, got %q", c.ID, o.ID)
			}
			return o, p.ValidateObservation(o)
		})
	})
}

func withTraceIO(cmd *exec.Cmd, lean bool, run func(*json.Encoder, *bufio.Reader) error) (err error) {
	input, err := cmd.StdinPipe()
	if err != nil {
		return err
	}
	defer input.Close()
	output, err := cmd.StdoutPipe()
	if err != nil {
		return err
	}
	defer output.Close()
	var stderr traceLog
	cmd.Stderr = &stderr
	if err = cmd.Start(); err != nil {
		return err
	}
	defer func() {
		input.Close()
		if err != nil {
			_ = cmd.Process.Kill()
		}
		if e := cmd.Wait(); e != nil {
			err = errors.Join(err, fmt.Errorf("trace driver: %w %.1500s", e, stderr.String()))
		}
	}()
	enc, reader := json.NewEncoder(input), bufio.NewReader(output)
	// Ignore package initialization logs before the native test redirects stdout.
	if !lean {
		for {
			line, e := reader.ReadSlice('\n')
			if e == bufio.ErrBufferFull {
				continue
			}
			if e != nil {
				return fmt.Errorf("starting native trace: %w", e)
			}
			if string(line) == "vergo-trace-ready\n" {
				break
			}
		}
	}
	err = run(enc, reader)
	if err != nil {
		return err
	}
	if err = input.Close(); err != nil {
		return err
	}
	if _, e := reader.ReadByte(); e != io.EOF {
		return errors.New("unexpected trailing trace output")
	}
	return nil
}

func (m *Machine) Run(ctx context.Context, dir string, opts TraceOptions) (TraceResult, error) {
	var out TraceResult
	if opts.Traces < 1 || opts.Depth < 1 {
		return out, fmt.Errorf("expected positive trace and depth budgets")
	}
	ctx, cancel := context.WithTimeout(ctx, 5*time.Minute)
	defer cancel()
	tmp, err := os.MkdirTemp("", "vergo-machine-*")
	if err != nil {
		return out, err
	}
	defer os.RemoveAll(tmp)
	lean, err := prepareLean(ctx, m.plans[0].Platform, tmp, m.model, m.driver)
	if err != nil {
		return out, err
	}
	native, err := prepareNative(ctx, dir, tmp, m.plans[0], m.roots[0].Package, func(pkg string) (string, error) { return machineNativeDriver(pkg, m.plans, m.roots) })
	if err != nil {
		return out, err
	}
	err = withStepRunner(lean, true, func(l stepRunner) error {
		return withStepRunner(native, false, func(g stepRunner) error {
			if opts.Oracle == nil {
				return m.drive(opts, l, g, &out)
			}
			out.Oracle = &TraceOracleResult{}
			return withHistory(ctx, m.plans[0].Platform, *opts.Oracle, func(check historyCheck) error {
				opts.history = check
				return m.drive(opts, l, g, &out)
			})
		})
	})
	if ctx.Err() != nil {
		return out, ctx.Err()
	}
	return out, err
}
