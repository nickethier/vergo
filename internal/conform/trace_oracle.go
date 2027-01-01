package conform

import (
	"bufio"
	"context"
	"encoding/json"
	"fmt"
	"os"

	"github.com/nickethier/vergo/internal/core"
)

// TraceOracleResult tracks the first prefix with no possible abstract history.
// Concrete differences remain diagnostic in relational mode.
type TraceOracleResult struct {
	Checked     int    `json:"checked_steps"`
	Differences int    `json:"differing_steps"`
	Backend     string `json:"first_backend,omitempty"`
}

type historyCheck func(id string, initial []string, action Action, lean, native Observation) (string, error)

// Independent user module. Neither the translated model nor any target code
// is imported here. Never trim a frontier to make a budget appear sufficient.
const historyDriver = `import Model
import Lean.Data.Json

namespace VergoHistory
structure Input where
  id : String
  start : Option (List String)
  method : String
  args : List String
  model : List String
  native : List String
  deriving Lean.FromJson

def checkBudget (count : Nat) : IO Unit := do
  if count > 1024 then throw (IO.userError "trace oracle state budget exceeded")

def advance (states : List TraceState) (row : Input) (obs : List String) : IO (List TraceState) := do
  let mut next := []
  for state in states do
    let ys := traceNext state row.method row.args obs
    checkBudget (ys.length + next.length)
    next := ys ++ next
  return next.eraseDups

end VergoHistory
open VergoHistory

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut model := []
  let mut native := []
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let json ← IO.ofExcept (Lean.Json.parse line)
    let row : Input ← IO.ofExcept (Lean.fromJson? json)
    let mut verdict := "ok"
    if let some start := row.start then
      let candidates := traceInitial start
      checkBudget candidates.length
      model := candidates.eraseDups
      native := model
      if model.isEmpty then verdict := "initial"
    else
      model ← advance model row row.model
      native ← advance native row row.native
      if model.isEmpty then verdict := if native.isEmpty then "both" else "lean"
      else if native.isEmpty then verdict := "go"
    stdout.putStrLn (Lean.toJson [row.id, verdict]).compress
    stdout.flush
`

func withHistory(ctx context.Context, platform, src string, run func(historyCheck) error) error {
	dir, err := os.MkdirTemp("", "vergo-history-*")
	if err != nil {
		return err
	}
	defer os.RemoveAll(dir)
	cmd, err := prepareLean(ctx, platform, dir, src, historyDriver)
	if err != nil {
		return err
	}
	return withTraceIO(cmd, true, func(enc *json.Encoder, reader *bufio.Reader) error {
		return run(func(id string, initial []string, a Action, l, g Observation) (string, error) {
			obs := func(o Observation) []string {
				if o.Status == core.Panicked {
					return []string{"panic"}
				}
				return append([]string{"returned"}, o.Results...)
			}
			if a.Args == nil {
				a.Args = []string{}
			}
			if err := enc.Encode(map[string]any{"id": id, "start": initial, "method": a.Method, "args": a.Args, "model": obs(l), "native": obs(g)}); err != nil {
				return "", err
			}
			line, err := reader.ReadBytes('\n')
			if err != nil {
				return "", err
			}
			var response []string
			if err := json.Unmarshal(line, &response); err != nil || len(response) != 2 || response[0] != id {
				return "", fmt.Errorf("invalid oracle response: %.500s", line)
			}
			switch response[1] {
			case "ok":
				return "", nil
			case "initial", "both", "lean", "go":
				return response[1], nil
			default:
				return "", fmt.Errorf("unknown oracle verdict %q", response[1])
			}
		})
	})
}
