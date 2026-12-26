package core_test

import (
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const variantFixture = "../../testdata/conformance/m93_interfaces"

// Compare compiled functions that look behind interfaces with fresh and restored
// IR and both Lean definitions. The fields of the types that an interface does
// not hold get junk, so the results show whether anything reads them.
func TestOpenInterfaces(t *testing.T) {
	checkPointerValues(t, variantFixture, "TestNativeInterfaces", "variants", map[string]pointerShape{
		"Area":              {pointerTotal, 7},
		"Block.Ready":       {pointerTotal, 3},
		"Class":             {pointerTotal, 20},
		"Classes":           {pointerTotal, 2},
		"Cost":              {pointerPanics, 11},
		"First":             {pointerPanics, 20},
		"Known":             {pointerTotal, 5},
		"Last":              {pointerLoops, 5},
		"Literal":           {pointerTotal, 5},
		"Message.GetBody":   {pointerTotal, 12},
		"Message.GetNumber": {pointerTotal, 12},
		"Message.GetText":   {pointerPanics, 12},
		"Must":              {pointerPanics, 20},
		"NewBlock":          {pointerTotal, 3},
		"NewText":           {pointerTotal, 2},
		"NilCall":           {pointerPanics, 1},
		"Or":                {pointerTotal, 20},
		"Pick":              {pointerTotal, 5},
		"Picked":            {pointerPanics, 5},
		"Reads":             {pointerTotal, 2},
		"Size":              {pointerTotal, 20},
		"Texts":             {pointerLoops, 5},
	}, "Class", "Classes", "Known", "Last", "Literal", "Must", "NilCall", "Or")
}

func TestOpenInterfaceUses(t *testing.T) {
	const unknown = "that can hold values of unknown types"
	for name, want := range map[string]string{
		"Equal":       "comparison of two interfaces",
		"Open":        "method call on an interface " + unknown,
		"Recursive":   "field L of type",
		"Stale":       "store to a local variable after its address was used",
		"StaleAppend": "use of elements that an earlier append or store may have overwritten",
		"StaleCall":   "unsupported receiver use",
		"StaleList":   "store to a slice that something else may read",
		"StaleMap":    "changes after something else can hold it",
		"Stringer":    "type assertion to an interface",
		"Widen":       "conversion of an interface " + unknown,
		"Write":       "unsupported local storage",
	} {
		if _, err := core.Load(variantFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
}

// Validate must reject serialized IR that takes a value from an interface
// without a test for its type, or that changes the layout of an interface.
func TestOpenInterfaceBoundary(t *testing.T) {
	const body = "record:example.org/vergo/conformance/m93.Body"
	const taken = "a value is taken from an interface that may hold another type"
	record := func(key string, change func(*core.Record)) func(*core.Program) {
		return func(p *core.Program) {
			r := p.Records[key]
			r.Fields, r.Types = slices.Clone(r.Fields), slices.Clone(r.Types)
			change(&r)
			p.Records[key] = r
		}
	}
	for name, tc := range map[string]struct {
		load, want string
		change     func(*core.Program)
	}{
		"no test":    {"Must", taken, func(p *core.Program) { *p.Entry = *p.Entry.Yes }},
		"other side": {"Must", taken, func(p *core.Program) { p.Entry.Yes, p.Entry.No = p.Entry.No, p.Entry.Yes }},
		"other kind": {"Cost", taken, func(p *core.Program) { p.Entry.Cond.Args[1].Value = "2" }},
		"no kind":    {"Cost", taken, func(p *core.Program) { p.Entry.Cond.Args[1].Value = "0" }},
		"other operator": {"Must", taken, func(p *core.Program) {
			p.Entry.Cond.Op = "!="
		}},
		"loop": {"Texts", taken, func(p *core.Program) {
			var unguard func(*core.Node)
			unguard = func(n *core.Node) {
				for n.Cond != nil && n.Cond.Op == "==" {
					*n = *n.Yes
				}
				if n.Yes != nil {
					unguard(n.Yes)
					unguard(n.No)
				}
			}
			unguard(p.Step)
		}},
		"not marked":  {"Cost", "invalid record", record(body, func(r *core.Record) { r.Variant = false })},
		"wrong field": {"Cost", "invalid field", record(body, func(r *core.Record) { r.Types[0].Field = 2 })},
		"same type":   {"Cost", "invalid type", record(body, func(r *core.Record) { r.Types[1].Type = r.Types[0].Type })},
		"no field":    {"Cost", "invalid interface record", record(body, func(r *core.Record) { r.Types = r.Types[:2] })},
		"kind type":   {"Must", "", record("record:any", func(r *core.Record) { r.Fields[0].Type = "uint16" })},
		"kind name":   {"Must", "invalid interface record", record("record:any", func(r *core.Record) { r.Fields[0].Name = "Tag" })},
	} {
		t.Run(name, func(t *testing.T) {
			p, _ := replayModel(t, evalLoad(t, variantFixture, ".", tc.load))
			tc.change(p)
			if err := core.Validate(p); err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("want %q, got %v", tc.want, err)
			}
		})
	}
}
