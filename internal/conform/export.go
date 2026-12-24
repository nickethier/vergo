package conform

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"go/format"
	"go/token"
	"regexp"
	"slices"
	"strings"

	"github.com/nickethier/vergo/internal/core"
)

// RegressionTest renders reviewed expectations as ordinary Go source. The
// caller supplies freshly resolved plans in execution order, one per step.
func RegressionTest(pkg, source, digest string, plans []Plan, roots []*core.Program, records []Record) ([]byte, error) {
	if !token.IsIdentifier(pkg) || pkg == "_" {
		return nil, fmt.Errorf("invalid Go package name")
	}
	if source != "go" && source != "lean" {
		return nil, fmt.Errorf("select go or lean expectations")
	}
	if d, err := hex.DecodeString(digest); err != nil || len(d) != sha256.Size {
		return nil, fmt.Errorf("invalid artifact SHA256")
	}
	if len(records) == 0 || len(plans) != len(records) || len(roots) != len(records) {
		return nil, fmt.Errorf("expected one plan and root per regression step")
	}
	platform := plans[0].Platform
	if !regexp.MustCompile(`^[a-z0-9]+/[a-z0-9]+$`).MatchString(platform) {
		return nil, fmt.Errorf("invalid target platform")
	}
	// Exclude the file on other widths before type checking target-sized literals.
	os, arch, _ := strings.Cut(platform, "/")
	var b strings.Builder
	fmt.Fprintf(&b, `//go:build %s && %s

// Vergo regression. Expected behavior selected from %s.
// Artifact SHA256 %s
package %s

import ("testing";"runtime")

func TestVergoRegression_%s(t *testing.T) {
 if runtime.GOOS+"/"+runtime.GOARCH != %q { t.Skip("different target platform") }
`, os, arch, source, digest, pkg, digest[:16], platform)

	var state []string
	for i, r := range records {
		plan, p := plans[i], roots[i]
		if err := plan.ValidateProgram(p); err != nil {
			return nil, err
		}
		if plan.Platform != platform || p.Package != roots[0].Package {
			return nil, fmt.Errorf("inconsistent regression targets")
		}
		if err := plan.ValidateCase(r.Case); err != nil {
			return nil, err
		}
		want := r.Go
		if source == "lean" {
			want = r.Lean
		}
		if want.Status != core.Returned || want.ID != r.Case.ID {
			return nil, fmt.Errorf("step %d requires a matching normal return", i+1)
		}
		if err := plan.ValidateObservation(want); err != nil {
			return nil, err
		}
		if len(want.Results)+len(want.PostState) == 0 {
			return nil, fmt.Errorf("no observable result at step %d", i+1)
		}
		if len(records) > 1 {
			if !plan.Receiver || p.WritableReceiver || p.ReadOnlyReceiver || len(p.Inputs) == 0 || len(p.Results) == 0 || p.Inputs[0] != p.Results[0] || p.Inputs[0] != roots[0].Inputs[0] {
				return nil, fmt.Errorf("step %d must return the machine state first", i+1)
			}
			n := len(p.Records[p.Inputs[0]].Fields)
			if n == 0 || i > 0 && !slices.Equal(state, r.Case.Inputs[:n]) {
				return nil, fmt.Errorf("inconsistent machine state at step %d", i+1)
			}
			state = want.Results[:n]
		}
		if err := writeRegressionStep(&b, i+1, i+1 < len(records), p, plan, r.Case.Inputs, want); err != nil {
			return nil, err
		}
	}
	b.WriteString("}\n")
	return format.Source([]byte(b.String()))
}

// Scalar values have already passed the canonical boolean/decimal checks.
// Keep them as untyped constants so Go also accepts named scalar parameters.
func writeRegressionStep(b *strings.Builder, step int, advance bool, p *core.Program, plan Plan, inputs []string, want Observation) error {
	var args []string
	for _, typ := range p.Inputs {
		rec, ok := p.Records[typ]
		if !ok {
			args = append(args, inputs[0])
			inputs = inputs[1:]
			continue
		}
		if !token.IsIdentifier(rec.Name) || typ != "record:"+p.Package+"."+rec.Name {
			return fmt.Errorf("unsupported input record %q", typ)
		}
		var fs []string
		for _, f := range rec.Fields {
			if !token.IsIdentifier(f.Name) {
				return fmt.Errorf("invalid record field")
			}
			fs = append(fs, f.Name+": "+inputs[0])
			inputs = inputs[1:]
		}
		args = append(args, rec.Name+"{"+strings.Join(fs, ",")+"}")
	}
	call := plan.Function
	if plan.Receiver {
		typ, method, _ := strings.Cut(call, ".")
		if !token.IsIdentifier(typ) || !token.IsIdentifier(method) || len(args) == 0 {
			return fmt.Errorf("unsupported receiver")
		}
		if _, ok := p.Records[p.Inputs[0]]; !ok {
			args[0] = typ + "(" + args[0] + ")" // Only the named type has the method.
		}
		if step == 1 {
			fmt.Fprintf(b, "receiver := %s\n", args[0])
		}
		call = "receiver." + method
		args = args[1:]
	} else if !token.IsIdentifier(call) {
		return fmt.Errorf("unsupported function %q", call)
	}
	ordinary, post := p.ValueResults()
	var vars []string
	for i := range ordinary {
		vars = append(vars, fmt.Sprintf("step%dResult%d", step, i))
	}
	if len(vars) > 0 {
		fmt.Fprintf(b, "%s := ", strings.Join(vars, ","))
	}
	fmt.Fprintf(b, "%s(%s)\n", call, strings.Join(args, ","))
	values := slices.Concat(want.Results, want.PostState)
	if post != "" {
		vars = append(vars, "receiver")
	}
	for i, typ := range p.Results {
		check := func(expr string) {
			fmt.Fprintf(b, "if got := %s; got != %s { t.Fatalf(\"step %d: %s = %%v, want %s\", got) }\n", expr, values[0], step, expr, values[0])
			values = values[1:]
		}
		if rec, ok := p.Records[typ]; ok {
			// A pointer can be nil beside an error, where the model has a zero struct.
			null := slices.Contains(p.NilResults, i) && want.Results[len(ordinary)-1] == "true"
			if null {
				fmt.Fprintf(b, "if %s != nil {\n", vars[i])
			}
			for _, f := range rec.Fields {
				if !token.IsIdentifier(f.Name) {
					return fmt.Errorf("invalid record field")
				}
				check(vars[i] + "." + f.Name)
			}
			if null {
				b.WriteString("}\n")
			}
		} else if core.IsErrorFlag(typ) {
			check("(" + vars[i] + " != nil)")
		} else {
			check(vars[i])
		}
	}
	if advance {
		fmt.Fprintf(b, "receiver = %s\n\n", vars[0])
	}
	return nil
}
