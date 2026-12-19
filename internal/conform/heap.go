package conform

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"io"
	"reflect"
	"slices"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/manifest"
)

// Object IDs are one-based indices into Objects. Zero is always nil.
// Each row is a record in field order or an entire backing array.
type HeapCase struct {
	ID      string      `json:"id"`
	Objects [][]string  `json:"objects"`
	Roots   []int       `json:"roots,omitempty"`
	Windows []WindowRef `json:"windows,omitempty"`
	Args    []string    `json:"args,omitempty"`
	Surplus int         `json:"surplus,omitempty"`
}

type WindowRef struct {
	Object   int `json:"object"`
	Offset   int `json:"offset"`
	Length   int `json:"length"`
	Capacity int `json:"capacity"`
}

// Post keeps a snapshot per pointer root (so stale aliases are visible)
// or per input backing array. Cells includes the returned window's spare.
type HeapObservation struct {
	ID      string     `json:"id"`
	Results []string   `json:"results,omitempty"`
	Post    [][]string `json:"post"`
	Window  *WindowRef `json:"window,omitempty"`
	Cells   []string   `json:"cells,omitempty"`
}

type HeapRecord struct {
	Case HeapCase        `json:"case"`
	Lean HeapObservation `json:"lean"`
	Go   HeapObservation `json:"go"`
}

func (r HeapRecord) Match() bool {
	a, b := r.Lean, r.Go
	return a.ID == b.ID && slices.Equal(a.Results, b.Results) &&
		slices.EqualFunc(a.Post, b.Post, slices.Equal[[]string]) &&
		reflect.DeepEqual(a.Window, b.Window) && slices.Equal(a.Cells, b.Cells)
}

type HeapArtifact struct {
	Kind     string       `json:"kind"`
	Version  int          `json:"version"`
	Plan     Plan         `json:"plan"`
	Evidence Evidence     `json:"evidence"`
	Records  []HeapRecord `json:"records"`
}

func decodeHeap(data []byte, v any) error {
	d := json.NewDecoder(bytes.NewReader(data))
	d.DisallowUnknownFields()
	if err := d.Decode(v); err != nil {
		return err
	}
	if d.Decode(new(any)) != io.EOF {
		return fmt.Errorf("trailing heap data")
	}
	return nil
}

func DecodeHeapCases(data []byte) ([]HeapCase, error) {
	var b struct {
		Version int        `json:"version"`
		Cases   []HeapCase `json:"cases"`
	}
	if err := decodeHeap(data, &b); err != nil {
		return nil, err
	}
	if b.Version != Version || len(b.Cases) == 0 {
		return nil, fmt.Errorf("invalid heap batch version or empty cases")
	}
	return b.Cases, nil
}

func DecodeHeapArtifact(data []byte) (HeapArtifact, error) {
	var a HeapArtifact
	err := decodeHeap(data, &a)
	return a, err
}

// Inputs and Results describe ordinary values. PostState describes a
// single record or cell. The validated program supplies the root count.
func NewHeapPlan(t manifest.Target, platform string, p *core.Program) (Plan, error) {
	plan, err := basePlan(t, platform, p)
	if err != nil {
		return Plan{}, err
	}
	n := p.MemoryWidth()
	if plan.Receiver || p.HasMaps() || len(p.TypeArgs) > 0 || n > 16 || (n == 0 && !p.HasStorage()) {
		return Plan{}, fmt.Errorf("unsupported heap boundary for %s", t.Func)
	}
	state := "uint64"
	if p.HasStorage() {
		if len(p.Inputs) > 16 {
			return Plan{}, fmt.Errorf("too many storage roots")
		}
	} else {
		state = p.Inputs[n]
		if rec, ok := p.Records[state]; !ok || state != "record:"+p.Package+"."+rec.Name || len(rec.Fields) > 64 {
			return Plan{}, fmt.Errorf("expected local record snapshots with at most 64 fields")
		}
		if plan.Inputs, err = fields(p, "input", p.Inputs[2*n:]); err != nil {
			return Plan{}, err
		}
		if plan.Results, err = fields(p, "result", p.Results[:len(p.Results)-n]); err != nil {
			return Plan{}, err
		}
	}
	plan.PostState, err = fields(p, "postState", []string{state})
	return plan, err
}

func (w WindowRef) valid(objects [][]string) bool {
	if w.Object == 0 {
		return w == (WindowRef{})
	}
	return w.Object > 0 && w.Object <= len(objects) && w.Offset >= 0 && w.Length >= 0 && w.Length <= w.Capacity && w.Capacity <= len(objects[w.Object-1])-w.Offset
}

func (plan Plan) validateRow(storage bool, row []string) error {
	if !storage {
		return validateValues(plan.PostState, row)
	}
	for _, v := range row {
		if err := validateValues(plan.PostState, []string{v}); err != nil {
			return err
		}
	}
	return nil
}

func (plan Plan) validateHeap(p *core.Program, cases []HeapCase) error {
	current, err := NewHeapPlan(manifest.Target{Name: plan.Target, Package: plan.Package, Func: plan.Function}, plan.Platform, p)
	if err != nil {
		return err
	}
	if !reflect.DeepEqual(current, plan) {
		return fmt.Errorf("heap plan does not match program")
	}
	if len(cases) == 0 || len(cases) > 256 {
		return fmt.Errorf("expected 1–256 heap cases")
	}
	seen := map[string]bool{}
	for _, c := range cases {
		if c.ID == "" || seen[c.ID] || len(c.ID) > 128 {
			return fmt.Errorf("missing, duplicate or oversized heap case ID")
		}
		seen[c.ID] = true
		if err := plan.validateGraph(p, c); err != nil {
			return fmt.Errorf("heap case %q: %w", c.ID, err)
		}
	}
	return nil
}

func (plan Plan) validateGraph(p *core.Program, c HeapCase) error {
	if err := validateValues(plan.Inputs, c.Args); err != nil {
		return err
	}
	if len(c.Objects) > 16 || len(c.Roots) != p.MemoryWidth() {
		return fmt.Errorf("invalid object or pointer count")
	}
	used := make([]bool, len(c.Objects)+1)
	if p.HasStorage() {
		if len(c.Windows) != len(p.Inputs) || c.Surplus < 0 || c.Surplus > 64 {
			return fmt.Errorf("invalid window count or growth surplus")
		}
		for _, w := range c.Windows {
			if !w.valid(c.Objects) {
				return fmt.Errorf("invalid window %+v", w)
			}
			used[w.Object] = true
		}
	} else {
		if len(c.Windows) != 0 || c.Surplus != 0 {
			return fmt.Errorf("unexpected storage inputs")
		}
		for _, id := range c.Roots {
			if id < 0 || id > len(c.Objects) {
				return fmt.Errorf("unknown object %d", id)
			}
			used[id] = true
		}
	}
	for i, row := range c.Objects {
		if !used[i+1] || row == nil || len(row) > 64 {
			return fmt.Errorf("unreachable, null or oversized object %d", i+1)
		}
		if err := plan.validateRow(p.HasStorage(), row); err != nil {
			return err
		}
	}
	return nil
}

func (plan Plan) validateObservation(c HeapCase, o HeapObservation) error {
	if o.ID != c.ID {
		return fmt.Errorf("unexpected observation ID %q", o.ID)
	}
	if err := validateValues(plan.Results, o.Results); err != nil {
		return err
	}
	storage := len(c.Windows) > 0
	if storage {
		w := o.Window
		if w == nil || len(o.Post) != len(c.Objects) || w.Capacity != len(o.Cells) {
			return fmt.Errorf("invalid storage result shape")
		}
		fresh := len(c.Objects) + 1
		switch {
		case w.Object == fresh:
			if w.Offset != 0 || w.Length < 0 || w.Length > w.Capacity {
				return fmt.Errorf("invalid private window")
			}
		case !w.valid(c.Objects) || w.Object != 0 && w.Capacity == 0:
			return fmt.Errorf("invalid borrowed window")
		}
		if err := plan.validateRow(true, o.Cells); err != nil {
			return err
		}
	} else if o.Window != nil || len(o.Cells) != 0 || len(o.Post) != len(c.Roots) {
		return fmt.Errorf("invalid pointer result shape")
	}
	for i, row := range o.Post {
		if storage && len(row) != len(c.Objects[i]) {
			return fmt.Errorf("resized backing object %d", i+1)
		}
		if err := plan.validateRow(storage, row); err != nil {
			return err
		}
	}
	return nil
}

func (a HeapArtifact) Validate(p *core.Program) error {
	if a.Kind != "heap" || a.Version != Version {
		return fmt.Errorf("invalid heap artifact header")
	}
	cases := make([]HeapCase, len(a.Records))
	for i, r := range a.Records {
		cases[i] = r.Case
	}
	if err := a.Plan.validateHeap(p, cases); err != nil {
		return err
	}
	return a.Plan.validateRecords(a.Records)
}

func (plan Plan) validateRecords(records []HeapRecord) error {
	for _, r := range records {
		if err := plan.validateObservation(r.Case, r.Lean); err != nil {
			return fmt.Errorf("Lean case %q: %w", r.Case.ID, err)
		}
		if err := plan.validateObservation(r.Case, r.Go); err != nil {
			return fmt.Errorf("Go case %q: %w", r.Case.ID, err)
		}
	}
	return nil
}

// RunHeap checks the entire graph batch and optional replay digest before
// starting either runner. A rejected model call cannot count as agreement.
func RunHeap(ctx context.Context, root string, plan Plan, p *core.Program, cases []HeapCase, check func(string) error) ([]HeapRecord, string, error) {
	if err := plan.validateHeap(p, cases); err != nil {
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
	lean, err := runHeapLean(ctx, model, abi, plan, p, cases)
	if err != nil {
		return nil, digest, err
	}
	native, err := runHeapNative(ctx, root, plan, p, cases)
	if err != nil {
		return nil, digest, err
	}
	if len(lean) != len(cases) || len(native) != len(cases) {
		return nil, digest, fmt.Errorf("incomplete heap observations")
	}
	records := make([]HeapRecord, len(cases))
	for i, c := range cases {
		records[i] = HeapRecord{c, lean[i], native[i]}
	}
	return records, digest, plan.validateRecords(records)
}
