// Package modreplay traces one selected caller using the native Go toolchain.
// An observation is a concrete execution, never proof of a universal claim.
package modreplay

import (
	"context"
	"encoding/json"
	"fmt"
	"go/ast"
	"go/types"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strconv"
	"strings"

	"github.com/nickethier/vergo/internal/gotarget"
	mc "github.com/nickethier/vergo/internal/modcontract"
	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/types/typeutil"
)

// Observe returns the actual arguments of exactly one invocation at site.
// Like go test, this executes the selected package and its initializers.
// Only trusted production sources and native scalar calls are supported.
func Observe(ctx context.Context, dir string, sel mc.Selection, site mc.Site, inputs []uint64) ([]uint64, error) {
	src, err := mc.Load(ctx, dir, sel)
	if err != nil {
		return nil, err
	}
	if src.Scope.GOOS != runtime.GOOS || src.Scope.GOARCH != runtime.GOARCH {
		return nil, fmt.Errorf("replay requires a native build")
	}
	if _, err := mc.Prepare(src); err != nil {
		return nil, err
	}
	inv, err := mc.DiscoverCalls(src, []mc.Target{site.Callee})
	if err != nil {
		return nil, err
	}
	matches := 0
	for _, s := range inv.Sites {
		if s == site {
			matches++
		}
	}
	if matches != 1 || slices.ContainsFunc(inv.Gaps, func(g mc.Gap) bool { return g.At == site.At }) {
		return nil, fmt.Errorf("unresolved or stale call at %s", site.At)
	}
	for _, pkg := range src.Packages {
		if pkg.ForTest == "" && pkg.PkgPath == site.Caller.Package {
			return observePackage(ctx, dir, pkg, src.Scope, site, inputs)
		}
	}
	return nil, fmt.Errorf("missing production caller %v", site.Caller)
}

func observePackage(ctx context.Context, dir string, pkg *packages.Package, scope mc.Selection, site mc.Site, inputs []uint64) ([]uint64, error) {
	// Generated code must use the predeclared types and operations. A
	// caller package can legally define its own append, len or recover.
	for _, name := range []string{"append", "len", "recover", "bool", "uint8", "uint64", "nil"} {
		if pkg.Types.Scope().Lookup(name) != nil {
			return nil, fmt.Errorf("shadowed builtin %s prevents native replay", name)
		}
	}
	fn, ok := pkg.Types.Scope().Lookup(site.Caller.Name).(*types.Func)
	if !ok || fn.Signature().TypeParams().Len() != 0 || mc.TargetOf(fn, nil) != site.Caller {
		return nil, fmt.Errorf("expected a concrete package function")
	}
	args, err := literals(fn.Signature().Params(), inputs)
	if err != nil {
		return nil, err
	}
	for _, file := range pkg.Syntax {
		if pkg.Fset.PositionFor(file.Pos(), false).Filename != site.At.Filename {
			continue
		}
		for node := range ast.Preorder(file) {
			call, ok := node.(*ast.CallExpr)
			if !ok || pkg.Fset.PositionFor(call.Lparen, false) != site.At {
				continue
			}
			target := typeutil.StaticCallee(pkg.TypesInfo, call)
			if target == nil || mc.TargetOf(target, nil) != site.Callee || target.Signature().Recv() != nil || target.Signature().TypeParams().Len() != 0 {
				return nil, fmt.Errorf("expected a concrete direct call at %s", site.At)
			}
			start := pkg.Fset.PositionFor(call.Fun.Pos(), false).Offset
			end := pkg.Fset.PositionFor(call.Fun.End(), false).Offset
			return run(ctx, dir, scope, site, pkg.Name, args, target.Signature(), start, end)
		}
	}
	return nil, fmt.Errorf("missing production call at %s", site.At)
}

func scalar(t types.Type) (string, error) {
	switch types.Unalias(t) {
	case types.Typ[types.Uint64]:
		return "uint64", nil
	case types.Typ[types.Uint8]:
		return "uint8", nil
	case types.Typ[types.Bool]:
		return "bool", nil
	default:
		return "", fmt.Errorf("unsupported replay type %s", t)
	}
}

func literals(params *types.Tuple, inputs []uint64) (string, error) {
	if params.Len() != len(inputs) {
		return "", fmt.Errorf("wrong caller input count")
	}
	var args []string
	for i, x := range inputs {
		kind, err := scalar(params.At(i).Type())
		if err != nil {
			return "", err
		}
		if kind == "bool" && x > 1 || kind == "uint8" && x > 255 {
			return "", fmt.Errorf("input %d outside %s", i, kind)
		}
		s := strconv.FormatUint(x, 10)
		if kind == "bool" {
			s = "(1==" + s + ")"
		}
		args = append(args, s)
	}
	return strings.Join(args, ","), nil
}

// Wrap only the function operand. The original arguments remain in place
// and Go evaluates them exactly once before the recorder runs. A second
// observation is enough to reject a repeated site.
func wrapper(sig *types.Signature, name string) (string, error) {
	if sig.Results().Len() != 1 || sig.Variadic() {
		return "", fmt.Errorf("expected a single-result scalar callee")
	}
	result, err := scalar(sig.Results().At(0).Type())
	if err != nil {
		return "", err
	}
	var params, decls, args []string
	var record strings.Builder
	for i := 0; i < sig.Params().Len(); i++ {
		kind, err := scalar(sig.Params().At(i).Type())
		if err != nil {
			return "", err
		}
		arg := fmt.Sprintf("v%d", i)
		args = append(args, arg)
		params = append(params, kind)
		decls = append(decls, arg+" "+kind)
		if kind == "bool" {
			fmt.Fprintf(&record, "if %s { a[%d]=1 }\n", arg, i)
		} else {
			fmt.Fprintf(&record, "a[%d]=uint64(%s)\n", i, arg)
		}
	}
	ft := "func(" + strings.Join(params, ",") + ") " + result
	return fmt.Sprintf(`
var %[1]sTrace [][]uint64
func %[1]s(f %[2]s) %[2]s {
	return func(%[3]s) %[4]s {
		var a [%[5]d]uint64
		%[6]s
		if len(%[1]sTrace)<2 { %[1]sTrace=append(%[1]sTrace,a[:]) }
		return f(%[7]s)
	}
}
`, name, ft, strings.Join(decls, ","), result, len(args), record.String(), strings.Join(args, ",")), nil
}

const harness = `package %[1]s
import ("testing"; "os"; "encoding/json")
func TestMC%[2]s(t *testing.T) {
	%[2]sTrace=nil
	func(){
		defer func(){_ = recover()}()
		%[3]s(%[4]s)
	}()
	data,err:=json.Marshal(%[2]sTrace)
	if err!=nil { t.Fatal(err) }
	if err=os.WriteFile(%[5]q,data,0600);err!=nil { t.Fatal(err) }
}
`

func run(ctx context.Context, dir string, scope mc.Selection, site mc.Site, pkg, args string, sig *types.Signature, start, end int) ([]uint64, error) {
	tmp, err := os.MkdirTemp("", "vergoReplay")
	if err != nil {
		return nil, err
	}
	defer os.RemoveAll(tmp)
	name := filepath.Base(tmp)
	body, err := wrapper(sig, name)
	if err != nil {
		return nil, err
	}
	file := site.At.Filename
	data, err := os.ReadFile(file)
	if err != nil {
		return nil, err
	}
	if start < 0 || start >= end || end > site.At.Offset || site.At.Offset >= len(data) || data[site.At.Offset] != '(' {
		return nil, fmt.Errorf("source moved at %s", site.At)
	}
	patched := string(data[:start]) + name + "(" + string(data[start:end]) + ")" + string(data[end:]) + body
	result := filepath.Join(tmp, "trace.json")
	test := fmt.Sprintf(harness, pkg, name, site.Caller.Name, args, result)
	replacements := map[string]string{}
	// Exclude all existing tests, including TestMain and test-only init.
	parent := filepath.Dir(file)
	files, err := os.ReadDir(parent)
	if err != nil {
		return nil, err
	}
	for _, entry := range files {
		if strings.HasSuffix(entry.Name(), "_test.go") {
			replacements[filepath.Join(parent, entry.Name())] = ""
		}
	}
	for path, content := range map[string]string{file: patched, filepath.Join(parent, name+"_test.go"): test} {
		replacement := filepath.Join(tmp, filepath.Base(path))
		if err := os.WriteFile(replacement, []byte(content), 0600); err != nil {
			return nil, err
		}
		replacements[path] = replacement
	}
	overlay := filepath.Join(tmp, "overlay.json")
	config, err := json.Marshal(struct{ Replace map[string]string }{replacements})
	if err != nil {
		return nil, err
	}
	if err := os.WriteFile(overlay, config, 0600); err != nil {
		return nil, err
	}
	flags := []string{"test", "-overlay=" + overlay, "-vet=off", "-count=1", "-timeout=30s", "-run=^TestMC" + name + "$"}
	if len(scope.Tags) > 0 {
		flags = append(flags, "-tags="+strings.Join(scope.Tags, ","))
	}
	cmd := exec.CommandContext(ctx, "go", append(flags, site.Caller.Package)...)
	cmd.Dir = dir
	cmd.Env = gotarget.Platform(scope.GOOS + "/" + scope.GOARCH).Environ()
	if err := cmd.Run(); err != nil {
		return nil, fmt.Errorf("native replay failed at %s: %w", site.At, err)
	}
	raw, err := os.ReadFile(result)
	if err != nil {
		return nil, fmt.Errorf("missing native trace: %w", err)
	}
	var trace [][]uint64
	if err := json.Unmarshal(raw, &trace); err != nil || len(trace) != 1 || len(trace[0]) != sig.Params().Len() {
		return nil, fmt.Errorf("expected one complete observation at %s, got %d", site.At, len(trace))
	}
	if _, err := literals(sig.Params(), trace[0]); err != nil {
		return nil, fmt.Errorf("invalid native trace: %w", err)
	}
	return trace[0], nil
}
