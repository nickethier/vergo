package conform

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"io"
	"slices"
	"strconv"
	"strings"

	"github.com/nickethier/vergo/internal/core"
)

// runHeapLean projects validated heaps onto the generated model's input ABI.
// The graph never becomes Lean source. Identities are logical case-local IDs.
func runHeapLean(ctx context.Context, model string, abi core.RenderInterface, plan Plan, p *core.Program, cases []HeapCase) ([]HeapObservation, error) {
	if p.HasStorage() {
		return runStorageLean(ctx, model, plan, len(p.Inputs), cases)
	}
	driver, err := leanDriver(abi, 0)
	if err != nil {
		return nil, err
	}
	// The record ABI passes every identity first, then one snapshot per
	// root (including a zero placeholder for nil), then ordinary arguments.
	zero := make([]string, len(plan.PostState))
	for i, f := range plan.PostState {
		zero[i] = "0"
		if f.Type == "bool" {
			zero[i] = "false"
		}
	}
	inputs := make([]Case, len(cases))
	for i, c := range cases {
		var row []string
		for _, id := range c.Roots {
			row = append(row, strconv.Itoa(id))
		}
		for _, id := range c.Roots {
			values := zero
			if id != 0 {
				values = c.Objects[id-1]
			}
			row = append(row, values...)
		}
		inputs[i] = Case{Version: Version, ID: c.ID, Inputs: append(row, c.Args...)}
	}
	// The scalar decoder checks the entire tuple, including each snapshot.
	layout := Plan{Platform: plan.Platform, Results: plan.Results}
	for range p.MemoryWidth() {
		layout.PostState = append(layout.PostState, plan.PostState...)
	}
	rows, err := executeLean(ctx, layout, model, driver, inputs)
	if err != nil {
		return nil, err
	}
	out := make([]HeapObservation, len(rows))
	for i, row := range rows {
		if row.Status != core.Returned {
			return nil, fmt.Errorf("Lean heap case %q did not return (status %d)", row.ID, row.Status)
		}
		out[i] = HeapObservation{ID: row.ID, Results: row.Results}
		width := len(plan.PostState)
		for range p.MemoryWidth() {
			out[i].Post = append(out[i].Post, row.PostState[:width:width])
			row.PostState = row.PostState[width:]
		}
	}
	return out, nil
}

// Storage receives immutable borrows. A returned origin identifies the
// argument, not the backing object. Pass all cells through capacity so that
// reslicing and appending can observe data beyond the initial length.
func runStorageLean(ctx context.Context, model string, plan Plan, n int, cases []HeapCase) ([]HeapObservation, error) {
	var driver strings.Builder
	driver.WriteString(`import Model
import Lean.Data.Json

def nextWindow (xs : List Nat) : Option (Window × List Nat) := do
  let n :: cap :: rest := xs | none
  return (⟨rest.take n, (rest.take cap).drop n, 0, 0⟩, rest.drop cap)

def observeCase (row : List String) : Option (List String) := do
  let surplus :: xs ← row.mapM String.toNat? | none
`)
	var args []string
	for i := range n {
		fmt.Fprintf(&driver, "  let (w%d, xs) ← nextWindow xs\n", i)
		args = append(args, fmt.Sprintf("w%d", i))
	}
	fmt.Fprintf(&driver, `  guard xs.isEmpty
  let some w := implementation (fun _ _ => surplus) %s | none
  return [toString w.origin, toString w.offset, toString (Storage.len w)] ++
    (Storage.cells w).map toString

`, strings.Join(args, " "))
	driver.WriteString(leanBatchMain)
	var in bytes.Buffer
	enc := json.NewEncoder(&in)
	for _, c := range cases {
		row := []string{c.ID, strconv.Itoa(c.Surplus)}
		for _, w := range c.Windows {
			row = append(row, strconv.Itoa(w.Length), strconv.Itoa(w.Capacity))
			if w.Object != 0 {
				row = append(row, c.Objects[w.Object-1][w.Offset:w.Offset+w.Capacity]...)
			}
		}
		if err := enc.Encode(row); err != nil {
			return nil, err
		}
	}
	data, err := runLeanBatch(ctx, plan.Platform, model, driver.String(), &in)
	if err != nil {
		return nil, err
	}
	d := json.NewDecoder(bytes.NewReader(data))
	out := make([]HeapObservation, len(cases))
	for i, c := range cases {
		var row []string
		if err := d.Decode(&row); err != nil {
			return nil, fmt.Errorf("Lean storage case %q: %w", c.ID, err)
		}
		if len(row) < 4 || row[0] != c.ID {
			return nil, fmt.Errorf("expected Lean storage case %q", c.ID)
		}
		var meta [3]int
		for j, s := range row[1:4] {
			v, err := strconv.Atoi(s)
			if err != nil || v < 0 {
				return nil, fmt.Errorf("invalid Lean window metadata for %q", c.ID)
			}
			meta[j] = v
		}
		origin, offset, length := meta[0], meta[1], meta[2]
		cells := row[4:]
		if origin > len(c.Windows) || length > len(cells) {
			return nil, fmt.Errorf("invalid Lean window for %q", c.ID)
		}
		if err := plan.validateRow(true, cells); err != nil {
			return nil, fmt.Errorf("invalid Lean cell for %q: %w", c.ID, err)
		}
		w := WindowRef{Object: len(c.Objects) + 1, Length: length, Capacity: len(cells)}
		if origin != 0 {
			arg := c.Windows[origin-1]
			if offset > arg.Capacity-len(cells) {
				return nil, fmt.Errorf("Lean borrow exceeds argument capacity for %q", c.ID)
			}
			if arg.Object == 0 || len(cells) > 0 {
				w.Object = arg.Object
				w.Offset = arg.Offset + offset
			}
		}
		out[i] = HeapObservation{ID: c.ID, Window: &w, Cells: cells}
		for _, obj := range c.Objects {
			out[i].Post = append(out[i].Post, slices.Clone(obj))
		}
	}
	if d.Decode(new(any)) != io.EOF {
		return nil, fmt.Errorf("unexpected trailing Lean storage output")
	}
	return out, nil
}
