package main

import (
	"fmt"
	"go/types"
	"os"
	"path/filepath"
	"strings"

	"golang.org/x/tools/go/packages"
)

const wrapperFile = "zz_hunt.go"

// copyModule copies the module that holds a package, without its tests, and
// returns the copy of the package. Old modules have no go.mod.
func copyModule(dst, src string) (string, error) {
	src, err := filepath.Abs(src)
	if err != nil {
		return "", err
	}
	root := src
	for !exists(filepath.Join(root, "go.mod")) {
		up := filepath.Dir(root)
		if up == root {
			root = src
			break
		}
		root = up
	}
	if err := os.CopyFS(dst, os.DirFS(root)); err != nil {
		return "", err
	}
	if mod := filepath.Join(dst, "go.mod"); !exists(mod) {
		if err := os.WriteFile(mod, []byte("module x\n"), 0o600); err != nil {
			return "", err
		}
	}
	rel, err := filepath.Rel(root, src)
	if err != nil {
		return "", err
	}
	dir := filepath.Join(dst, rel)
	tests, err := filepath.Glob(filepath.Join(dir, "*_test.go"))
	for _, name := range tests {
		if err := os.Remove(name); err != nil {
			return "", err
		}
	}
	return dir, err
}

func exists(name string) bool {
	_, err := os.Stat(name)
	return err == nil
}

// writeWrappers adds an exported function for each method and function of a
// package that the comparison cannot call itself. A wrapper takes a value in
// place of a pointer and also returns it, and says only whether there is an
// error.
func writeWrappers(dir string) error {
	if err := os.RemoveAll(filepath.Join(dir, wrapperFile)); err != nil {
		return err
	}
	cfg := packages.Config{Dir: dir, Mode: packages.NeedName | packages.NeedTypes | packages.NeedSyntax | packages.NeedImports | packages.NeedDeps, Env: os.Environ()}
	ps, err := packages.Load(&cfg, ".")
	if err != nil {
		return err
	}
	if len(ps) != 1 || len(ps[0].Errors) != 0 {
		return fmt.Errorf("load %s: %v", dir, ps[0].Errors)
	}
	scope := ps[0].Types.Scope()
	var b strings.Builder
	for _, name := range scope.Names() {
		switch x := scope.Lookup(name).(type) {
		case *types.Func:
			b.WriteString(wrapper(x.Pkg(), "HuntFunc_"+name, name, nil, x.Signature()))
		case *types.TypeName:
			t, ok := x.Type().(*types.Named)
			if !ok || x.IsAlias() || t.TypeParams().Len() != 0 {
				continue
			}
			for m := range t.Methods() {
				b.WriteString(wrapper(x.Pkg(), "Hunt_"+name+"_"+m.Name(), "."+m.Name(), m.Signature().Recv(), m.Signature()))
			}
		}
	}
	imports := ""
	for _, name := range []string{"context", "iter"} { // typeName writes these.
		if strings.Contains(b.String(), name+".") {
			imports += "import \"" + name + "\"\n"
		}
	}
	return os.WriteFile(filepath.Join(dir, wrapperFile), []byte("package "+ps[0].Name+"\n\n"+imports+"\n"+b.String()), 0o600)
}

// wrapper writes a function that calls another one, or a method if recv is not
// nil. It returns "" if there is nothing to compare.
func wrapper(pkg *types.Package, name, callee string, recv *types.Var, sig *types.Signature) string {
	if sig.TypeParams().Len() != 0 || strings.HasSuffix(callee, "init") {
		return ""
	}
	var params, args, results, returned, changed []string
	add := func(t types.Type, variadic bool) bool {
		p := fmt.Sprintf("p%d", len(params))
		arg := p
		if ptr, ok := t.Underlying().(*types.Pointer); ok {
			t, arg = ptr.Elem(), "&"+p
			changed = append(changed, p)
			results = append(results, typeName(t))
		}
		if variadic {
			arg += "..."
		}
		params, args = append(params, p+" "+typeName(t)), append(args, arg)
		return givable(t, pkg)
	}
	var got []string
	var conv []string
	for v := range sig.Results().Variables() {
		r := fmt.Sprintf("r%d", len(got))
		got = append(got, r)
		t := v.Type()
		if types.Identical(t, types.Universe.Lookup("error").Type()) {
			conv, returned = append(conv, r+" != nil"), append(returned, "bool")
			continue
		}
		if !writable(t, pkg) {
			return ""
		}
		conv, returned = append(conv, r), append(returned, typeName(t))
	}
	if recv != nil && !add(recv.Type(), false) {
		return ""
	}
	for i := range sig.Params().Len() {
		if !add(sig.Params().At(i).Type(), sig.Variadic() && i == sig.Params().Len()-1) {
			return ""
		}
	}
	if recv != nil {
		callee, args = "("+args[0]+")"+callee, args[1:]
	}
	conv, returned = append(conv, changed...), append(returned, results...)
	if len(returned) == 0 {
		return ""
	}
	call := fmt.Sprintf("%s(%s)", callee, strings.Join(args, ", "))
	if len(got) != 0 {
		call = strings.Join(got, ", ") + " := " + call
	}
	return fmt.Sprintf("func %s(%s) (%s) {\n\t%s\n\treturn %s\n}\n\n", name, strings.Join(params, ", "), strings.Join(returned, ", "), call, strings.Join(conv, ", "))
}
