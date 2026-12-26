// Package conform describes concrete comparisons between compiled Go and Lean.
// Plans are derived from the selected build. Replay data never selects code.
package conform

import (
	"fmt"
	"go/types"
	"strconv"
	"strings"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/manifest"
)

const Version = 1

type Field struct {
	Path   string `json:"path"`
	Type   string `json:"type"`
	Bits   int    `json:"bits"`
	Signed bool   `json:"signed"`
}

type Plan struct {
	Target    string  `json:"target"`
	Platform  string  `json:"platform"`
	Package   string  `json:"package"`
	Function  string  `json:"function"`
	Bits      int     `json:"bits"`
	Receiver  bool    `json:"receiver"`
	Inputs    []Field `json:"inputs"`
	Results   []Field `json:"results"`
	PostState []Field `json:"postState"`
}

// NewPlan consumes the same root loaded for verification. Receiver methods
// take the receiver as input[0], including methods returning a value copy.
func NewPlan(t manifest.Target, platform string, p *core.Program) (Plan, error) {
	plan, err := basePlan(t, platform, p)
	if err != nil {
		return Plan{}, err
	}
	if p.MemoryWidth() > 0 || p.HasStorage() || p.HasUnwind() || p.Writable || p.MapOrder || len(p.TypeArgs) > 0 {
		return Plan{}, fmt.Errorf("unsupported conformance ABI for %s", t.Func)
	}
	results, state := p.ValueResults()
	if plan.Inputs, err = fields(p, "input", p.Inputs); err != nil {
		return Plan{}, err
	}
	if plan.Results, err = fields(p, "result", results); err != nil {
		return Plan{}, err
	}
	if state != "" {
		if plan.PostState, err = fields(p, "postState", []string{state}); err != nil {
			return Plan{}, err
		}
	}
	return plan, nil
}

func fields(p *core.Program, role string, ts []string) ([]Field, error) {
	var out []Field
	add := func(path, t string) error {
		bits, signed := core.IntegerLayout(t, p.Bits)
		// An error is observed as err != nil, and only as a result.
		if t == "bool" || role == "result" && core.IsErrorFlag(t) {
			bits = 1
		}
		if bits == 0 {
			return fmt.Errorf("%s: unsupported leaf type %q", path, t)
		}
		out = append(out, Field{path, t, bits, signed})
		return nil
	}
	for i, t := range ts {
		path := fmt.Sprintf("%s[%d]", role, i)
		if r, ok := p.Records[t]; ok {
			if len(r.Fields) == 0 {
				return nil, fmt.Errorf("%s: empty record", path)
			}
			for _, f := range r.Fields {
				if f.Name == "_" {
					return nil, fmt.Errorf("%s: blank field", path)
				}
				if err := add(path+"."+f.Name, f.Type); err != nil {
					return nil, err
				}
			}
		} else if err := add(path, t); err != nil {
			return nil, err
		}
	}
	return out, nil
}

func validateValues(fs []Field, vs []string) error {
	if len(fs) != len(vs) {
		return fmt.Errorf("got %d values, expected %d", len(vs), len(fs))
	}
	for i, f := range fs {
		v := vs[i]
		switch {
		case f.Type == "bool", core.IsErrorFlag(f.Type):
			if v == "true" || v == "false" {
				continue
			}
		case f.Signed:
			if n, err := strconv.ParseInt(v, 10, f.Bits); err == nil && strconv.FormatInt(n, 10) == v {
				continue
			}
		default:
			if n, err := strconv.ParseUint(v, 10, f.Bits); err == nil && strconv.FormatUint(n, 10) == v {
				continue
			}
		}
		return fmt.Errorf("%s: invalid %s value %q", f.Path, f.Type, v)
	}
	return nil
}

func basePlan(t manifest.Target, platform string, p *core.Program) (Plan, error) {
	if err := core.OnlyForRules([]*core.Program{p}); err != nil {
		return Plan{}, err
	}
	if p == nil || t.Name == "" || t.Package == "" || t.Func == "" || len(t.Machine) > 0 || t.Func != p.Function {
		return Plan{}, fmt.Errorf("expected a matching single function target %q", t.Name)
	}
	if err := core.Validate(p); err != nil {
		return Plan{}, err
	}
	os, arch, ok := strings.Cut(platform, "/")
	size := types.SizesFor("gc", arch)
	if !ok || os == "" || size == nil || size.Sizeof(types.Typ[types.Int])*8 != int64(p.Bits) {
		return Plan{}, fmt.Errorf("invalid platform %q for %d-bit program", platform, p.Bits)
	}
	return Plan{Target: t.Name, Platform: platform, Package: t.Package, Function: t.Func, Bits: p.Bits, Receiver: strings.Contains(t.Func, ".")}, nil
}
