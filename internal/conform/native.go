package conform

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"go/token"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"time"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/gotarget"
)

// RunNative builds and executes trusted Go code, including package initializers.
// Run without secrets in an isolated job. The temporary overlay, separate
// protocol file and timeout protect the harness, not the host. Every case gets
// fresh arguments and receiver storage, but package globals persist in a batch.
func RunNative(ctx context.Context, dir string, plan Plan, p *core.Program, cases []Case) ([]Observation, error) {
	if err := plan.ValidateProgram(p); err != nil {
		return nil, err
	}
	if err := plan.ValidateCases(cases); err != nil {
		return nil, err
	}
	out, err := nativeBatch[Observation](ctx, dir, plan, p.Package, cases, func(pkg string) (string, error) { return nativeSource(pkg, plan, p) })
	if err != nil {
		return nil, err
	}
	for i, r := range out {
		if r.ID != cases[i].ID {
			return nil, fmt.Errorf("native case %d: unexpected ID %q", i, r.ID)
		}
		if err = plan.ValidateObservation(r); err != nil {
			return nil, err
		}
	}
	return out, nil
}

// nativeBatch transports concrete inputs and outputs through private files.
// Each adapter checks its corresponding observation IDs and value schema.
func nativeBatch[O, C any](ctx context.Context, dir string, plan Plan, importPath string, cases []C, source func(string) (string, error)) ([]O, error) {
	ctx, cancel := context.WithTimeout(ctx, 5*time.Minute)
	defer cancel()
	tmp, err := os.MkdirTemp("", "vergo-native-*")
	if err != nil {
		return nil, err
	}
	defer os.RemoveAll(tmp)
	cmd, err := prepareNative(ctx, dir, tmp, plan, importPath, source)
	if err != nil {
		return nil, err
	}
	input, err := json.Marshal(cases)
	if err != nil {
		return nil, err
	}
	if err = os.WriteFile(filepath.Join(tmp, "inputs.json"), input, 0600); err != nil {
		return nil, err
	}
	if err = cmd.Run(); err != nil {
		if ctx.Err() != nil {
			return nil, ctx.Err()
		}
		return nil, fmt.Errorf("native %s: %w", plan.Platform, err)
	}
	data, err := os.ReadFile(filepath.Join(tmp, "observations.json"))
	if err != nil {
		return nil, err
	}
	var out []O
	if err = json.Unmarshal(data, &out); err != nil {
		return nil, err
	}
	if len(out) != len(cases) {
		return nil, fmt.Errorf("native returned %d rows for %d cases", len(out), len(cases))
	}
	return out, nil
}

// prepareNative builds an isolated test binary shared by batch and trace drivers.
func prepareNative(ctx context.Context, dir, tmp string, plan Plan, importPath string, source func(string) (string, error), buildFlags ...string) (*exec.Cmd, error) {
	goos, arch, ok := strings.Cut(plan.Platform, "/")
	if !ok || !token.IsIdentifier(goos) {
		return nil, fmt.Errorf("invalid platform %q", plan.Platform)
	}
	runner, err := nativeRunner(goos, arch)
	if err != nil {
		return nil, err
	}
	env := gotarget.Platform(plan.Platform).Environ()
	run := func(wd string, args ...string) ([]byte, error) {
		cmd := exec.CommandContext(ctx, args[0], args[1:]...)
		cmd.Dir = wd
		cmd.Env = env
		cmd.WaitDelay = time.Second
		out, err := cmd.Output()
		if ctx.Err() != nil {
			return nil, ctx.Err()
		}
		if err != nil {
			var exit *exec.ExitError
			if errors.As(err, &exit) {
				return nil, fmt.Errorf("native %s (%s): %w %.2000s", args[0], plan.Platform, err, exit.Stderr)
			}
			return nil, fmt.Errorf("native %s (%s): %w", args[0], plan.Platform, err)
		}
		return out, nil
	}
	info, err := run(dir, "go", "list", "-json=Dir,Name,ImportPath,TestGoFiles,XTestGoFiles", "--", plan.Package)
	if err != nil {
		return nil, err
	}
	var pkg struct {
		Dir, Name, ImportPath     string
		TestGoFiles, XTestGoFiles []string
	}
	if err = json.Unmarshal(info, &pkg); err != nil {
		return nil, err
	}
	if pkg.ImportPath != importPath {
		return nil, fmt.Errorf("native package %q differs from model %q", pkg.ImportPath, importPath)
	}
	src, err := source(pkg.Name)
	if err != nil {
		return nil, err
	}
	write := func(name string, v any) error {
		b, err := json.Marshal(v)
		if err != nil {
			return err
		}
		return os.WriteFile(filepath.Join(tmp, name), b, 0600)
	}
	file := filepath.Join(tmp, "adapter_test.go")
	if err = os.WriteFile(file, []byte(src), 0600); err != nil {
		return nil, err
	}
	// Exclude unrelated user tests, especially TestMain, from the adapter.
	replace := map[string]string{}
	for _, name := range append(pkg.TestGoFiles, pkg.XTestGoFiles...) {
		replace[filepath.Join(pkg.Dir, name)] = ""
	}
	replace[filepath.Join(pkg.Dir, "zz_vergo_conformance_test.go")] = file
	if err = write("overlay.json", map[string]any{"Replace": replace}); err != nil {
		return nil, err
	}
	exe := filepath.Join(tmp, "native.test")
	build := []string{"go", "test", "-vet=off", "-c", "-overlay", filepath.Join(tmp, "overlay.json"), "-o", exe}
	build = append(build, buildFlags...)
	if _, err = run(dir, append(build, "--", plan.Package)...); err != nil {
		return nil, err
	}
	args := []string{exe, "-test.run=^TestVergoConformance$"}
	if runner != "" {
		args = append([]string{runner}, args...)
	}
	cmd := exec.CommandContext(ctx, args[0], args[1:]...)
	cmd.Dir = tmp
	cmd.Env = env
	cmd.WaitDelay = time.Second
	return cmd, nil
}

// Honor the Go cross-execution convention. Linux amd64 kernels may run
// 386 directly. A failed direct execution must never retry as a host build.
func nativeRunner(goos, arch string) (string, error) {
	if goos == runtime.GOOS && arch == runtime.GOARCH {
		return "", nil
	}
	tool := "go_" + goos + "_" + arch + "_exec"
	runner, err := exec.LookPath(tool)
	if err == nil {
		return runner, nil
	}
	if errors.Is(err, exec.ErrNotFound) && runtime.GOOS == "linux" && runtime.GOARCH == "amd64" && goos == "linux" && arch == "386" {
		return "", nil
	}
	return "", fmt.Errorf("native %s/%s requires %s: %w", goos, arch, tool, err)
}

const nativeBatchMain = `func TestVergoConformance(t *testing.T){
 data,err:=os.ReadFile("inputs.json");if err!=nil{t.Fatal(err)}
 var batch []vergoInput
 if err=json.Unmarshal(data,&batch);err!=nil{t.Fatal(err)}
 rows:=make([]vergoOutput,len(batch))
 for i,x:=range batch{rows[i]=vergoInvoke(t,x)}
 data,err=json.Marshal(rows);if err!=nil{t.Fatal(err)}
 if err=os.WriteFile("observations.json",data,0600);err!=nil{t.Fatal(err)}
}
`

// Emit a direct Go call. Only source identifiers and signature metadata enter
// the adapter. Concrete values stay in a separate input file.
func nativeSource(pkg string, plan Plan, p *core.Program) (string, error) {
	var b strings.Builder
	fmt.Fprintf(&b, `package %s
import ("encoding/json"; "os"; "testing"; "fmt"; "strings"; "runtime")
type vergoInput struct{ ID string; Inputs []string }
type vergoOutput struct{ Version int; ID string; Status int; Results,PostState []string; Fault string }
`, pkg)
	b.WriteString(nativeBatchMain)
	if err := nativeInvoke(&b, "vergoInvoke", plan, p); err != nil {
		return "", err
	}
	return b.String(), nil
}

func nativeInvoke(b *strings.Builder, name string, plan Plan, p *core.Program) error {
	fmt.Fprintf(b, `func %s(t *testing.T,x vergoInput)(o vergoOutput){
 o.ID=x.ID
 o.Version=%d

`, name, Version)
	var args, ptrs []string
	for i, typ := range p.Inputs {
		name := fmt.Sprintf("arg%d", i)
		args = append(args, name)
		if rec, ok := p.Records[typ]; ok {
			if rec.Name == "" || typ != "record:"+p.Package+"."+rec.Name {
				return fmt.Errorf("unsupported native record %q", typ)
			}
			typ = rec.Name
			for _, f := range rec.Fields {
				// Scan into the primitive type, bypassing any user-defined Scanner.
				ptrs = append(ptrs, fmt.Sprintf("(*%s)(&%s.%s)", f.Type, name, f.Name))
			}
		} else {
			ptrs = append(ptrs, "&"+name)
		}
		fmt.Fprintf(b, "var %s %s\n", name, typ)
	}
	if len(ptrs) > 0 {
		fmt.Fprintf(b, "if _,err:=fmt.Fscan(strings.NewReader(strings.Join(x.Inputs,\" \")),%s);err!=nil{t.Fatal(err)}\n", strings.Join(ptrs, ","))
	}
	call := plan.Function
	if plan.Receiver {
		typ, method, _ := strings.Cut(call, ".")
		if len(args) == 0 || !token.IsIdentifier(typ) || !token.IsIdentifier(method) {
			return errors.New("invalid native receiver")
		}
		recv := args[0]
		if _, ok := p.Records[p.Inputs[0]]; !ok {
			recv = typ + "(" + recv + ")" // Only the named type has the method.
		}
		call = recv + "." + method
		args = args[1:]
	} else if !token.IsIdentifier(call) {
		return fmt.Errorf("unsupported native function %q", call)
	}

	var lhs, results, state []string
	ordinary, post := p.ValueResults()
	for i, typ := range p.Results {
		name := fmt.Sprintf("ret%d", i)
		dst := &results
		if post != "" && i == len(ordinary) {
			name = "arg0"
			dst = &state
		} else {
			lhs = append(lhs, name)
		}
		if rec, ok := p.Records[typ]; ok {
			for _, f := range rec.Fields {
				value := fmt.Sprintf("fmt.Sprint(%s(%s.%s))", f.Type, name, f.Name)
				if slices.Contains(p.NilResults, i) {
					// The model has a zero struct for a nil beside an error.
					zero := "0"
					if f.Type == "bool" {
						zero = "false"
					}
					value = fmt.Sprintf("func() string { if %s == nil && ret%d != nil { return %q }; return %s }()", name, len(ordinary)-1, zero, value)
				}
				*dst = append(*dst, value)
			}
		} else if core.IsErrorFlag(typ) {
			*dst = append(*dst, fmt.Sprintf("fmt.Sprint(%s != nil)", name))
		} else {
			*dst = append(*dst, fmt.Sprintf("fmt.Sprint(%s(%s))", typ, name))
		}
	}
	fmt.Fprintf(b, `defer func(){
 if v:=recover();v!=nil{
  o.Status=%d
  switch x:=v.(type){
  case runtime.Error:
    switch x.Error(){
    case "runtime error: integer divide by zero": o.Fault="divide-by-zero"
    case "runtime error: negative shift amount": o.Fault="negative-shift"
    default: if strings.HasPrefix(x.Error(),"runtime error: index out of range"){o.Fault="bounds"}
    }
  case int,int8,int16,int32,int64,uint,uint8,uint16,uint32,uint64,uintptr: o.Fault=fmt.Sprint(x)
  }
 }
 o.PostState=[]string{%s}
}()
`, core.Panicked, strings.Join(state, ","))
	if len(lhs) > 0 {
		fmt.Fprintf(b, "%s:=", strings.Join(lhs, ","))
	}
	fmt.Fprintf(b, "%s(%s)\no.Results=[]string{%s}\no.Status=%d\nreturn\n}\n", call, arguments(p, args), strings.Join(results, ","), core.Returned)
	return nil
}

// arguments writes the arguments of a Go call of p.
func arguments(p *core.Program, args []string) string {
	list := strings.Join(args, ",")
	if p.Variadic {
		list += "..."
	}
	return list
}
