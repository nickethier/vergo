package core

import (
	"cmp"
	"go/ast"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
)

// This file suggests rules about functions that Vergo cannot model. vergo try
// can still look for inputs that break them.

// suggestTried picks up to limit of the drafts, best first. Their functions
// have no model to look at, so it follows the calls in the source instead:
// vergo try runs the code, thousands of times and with made-up inputs.
func suggestTried(ps []*packages.Package, drafts []*draft, limit int) []SuggestedRule {
	slices.SortStableFunc(drafts, compareDrafts)
	reach := &callReach{pkgs: map[string]*packages.Package{}, decls: map[string]map[types.Object]*ast.FuncDecl{}}
	packages.Visit(ps, nil, func(p *packages.Package) {
		if reach.pkgs[p.PkgPath] == nil || p.ForTest != "" {
			reach.pkgs[p.PkgPath] = p
		}
	})
	var out []SuggestedRule
	used := map[string]bool{}
	for _, d := range drafts {
		if len(out) >= limit {
			break
		}
		if d.weak || used[d.symbol.QualifiedName] || !reach.harmless(d) || !d.check() {
			continue
		}
		used[d.symbol.QualifiedName] = true
		out = append(out, d.suggested())
	}
	return out
}

// harmlessPackages are packages of the standard library whose functions only
// compute something. vergo try can call them with any input.
var harmlessPackages = map[string]bool{
	"bufio": true, "bytes": true, "cmp": true, "container/heap": true, "container/list": true, "container/ring": true,
	"encoding": true, "encoding/base32": true, "encoding/base64": true, "encoding/binary": true, "encoding/csv": true, "encoding/gob": true, "encoding/hex": true, "encoding/json": true, "encoding/xml": true,
	"errors": true, "hash/crc32": true, "hash/crc64": true, "hash/fnv": true, "html": true, "io": true, "iter": true,
	"crypto/md5": true, "crypto/sha1": true, "crypto/sha256": true, "crypto/sha512": true,
	"maps": true, "math": true, "math/big": true, "math/bits": true, "math/cmplx": true, "mime": true,
	"net/netip": true, "net/textproto": true, "net/url": true, "path": true, "reflect": true, "regexp": true, "slices": true, "sort": true,
	"strconv": true, "strings": true, "unicode": true, "unicode/utf16": true, "unicode/utf8": true,
}

// harmlessFunctions are single functions of other packages.
var harmlessFunctions = map[string]bool{
	"fmt.Errorf": true, "fmt.Sprint": true, "fmt.Sprintf": true, "fmt.Sprintln": true,
	"path/filepath.Base": true, "path/filepath.Clean": true, "path/filepath.Dir": true, "path/filepath.Ext": true,
	"path/filepath.IsAbs": true, "path/filepath.Join": true, "path/filepath.Match": true, "path/filepath.Split": true,
	"net.ParseIP": true, "net.ParseCIDR": true, "net.SplitHostPort": true, "net.JoinHostPort": true,
	"net/http.StatusText": true, "net/http.CanonicalHeaderKey": true,
	"time.Date": true, "time.FixedZone": true, "time.LoadLocation": true, "time.Parse": true, "time.ParseDuration": true, "time.Since": true, "time.Until": true,
	"time.Now": true, "time.Unix": true, "time.UnixMilli": true, "time.UnixMicro": true,
}

// callReach follows calls through the source of a module and its dependencies.
type callReach struct {
	pkgs  map[string]*packages.Package
	decls map[string]map[types.Object]*ast.FuncDecl
}

// mostReached bounds the functions behind one suggestion.
const mostReached = 200

// harmless reports whether the function behind d can only compute something. It
// says no if it cannot tell, as for a call through an interface or a variable.
func (r *callReach) harmless(d *draft) bool {
	seen := map[*types.Func]bool{}
	queue := []*types.Func{d.fn}
	for len(queue) != 0 {
		fn := queue[0].Origin()
		queue = queue[1:]
		if seen[fn] {
			continue
		}
		if seen[fn] = true; len(seen) > mostReached {
			return false
		}
		if fn.Pkg() == nil { // The method of an error.
			continue
		}
		if recv := fn.Signature().Recv(); recv != nil && types.IsInterface(recv.Type()) {
			return false
		}
		path := fn.Pkg().Path()
		name := path + "." + fn.Name()
		if harmlessPackages[path] || harmlessFunctions[name] && fn.Signature().Recv() == nil || harmlessMethod(fn) {
			continue
		}
		p := r.pkgs[path]
		if p == nil || p.TypesInfo == nil || !ownPath(path, d.pkg.PkgPath) {
			return false // Another part of the standard library.
		}
		decl := r.decl(p, fn)
		if decl == nil || decl.Body == nil {
			return false
		}
		ok := true
		ast.Inspect(decl.Body, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.GoStmt, *ast.SelectStmt, *ast.SendStmt:
				ok = false
			case *ast.AssignStmt:
				for _, x := range n.Lhs {
					ok = ok && !shared(p.TypesInfo, x)
				}
			case *ast.IncDecStmt:
				ok = ok && !shared(p.TypesInfo, n.X)
			case *ast.Ident:
				switch obj := p.TypesInfo.Uses[n].(type) {
				case *types.Func:
					queue = append(queue, obj)
				case *types.Var:
					// What a variable or a field holds can do anything.
					if (obj.IsField() || obj.Pkg() != nil && obj.Parent() == obj.Pkg().Scope()) && holdsCode(obj.Type()) {
						ok = false
					}
				}
			}
			return ok
		})
		if !ok {
			return false
		}
	}
	return true
}

// shared reports whether x is part of a package variable. A function that
// changes one answers differently the next time.
func shared(info *types.Info, x ast.Expr) bool {
	for {
		switch e := x.(type) {
		case *ast.ParenExpr:
			x = e.X
		case *ast.IndexExpr:
			x = e.X
		case *ast.StarExpr:
			x = e.X
		case *ast.SelectorExpr:
			if v, ok := info.Uses[e.Sel].(*types.Var); ok && !v.IsField() {
				return true // a variable of another package
			}
			x = e.X
		case *ast.Ident:
			v, ok := info.Uses[e].(*types.Var)
			return ok && v.Pkg() != nil && v.Parent() == v.Pkg().Scope()
		default:
			return false
		}
	}
}

func holdsCode(t types.Type) bool {
	switch u := t.Underlying().(type) {
	case *types.Signature, *types.Chan:
		return true
	case *types.Interface:
		return u.NumMethods() != 0 && !isError(t)
	}
	return false
}

// harmlessMethod reports whether fn is a method of a time, which leaves out
// timers, or of an HTTP header.
func harmlessMethod(fn *types.Func) bool {
	recv := fn.Signature().Recv()
	if recv == nil {
		return false
	}
	t := recv.Type()
	if p, ok := t.(*types.Pointer); ok {
		t = p.Elem()
	}
	switch types.TypeString(t, nil) {
	case "time.Time", "time.Duration", "time.Month", "time.Weekday", "time.Location", "net/http.Header":
		return true
	}
	return false
}

// decl finds the source of fn. Variants of a package have their own objects, so
// it compares positions.
func (r *callReach) decl(p *packages.Package, fn *types.Func) *ast.FuncDecl {
	byObject := r.decls[p.ID]
	if byObject == nil {
		byObject = map[types.Object]*ast.FuncDecl{}
		for _, file := range p.Syntax {
			for _, node := range file.Decls {
				if decl, ok := node.(*ast.FuncDecl); ok {
					byObject[p.TypesInfo.Defs[decl.Name]] = decl
				}
			}
		}
		r.decls[p.ID] = byObject
	}
	if decl := byObject[fn]; decl != nil {
		return decl
	}
	for obj, decl := range byObject {
		if other, ok := obj.(*types.Func); ok && other.FullName() == fn.FullName() {
			return decl
		}
	}
	return nil
}

func compareDrafts(a, b *draft) int {
	return cmp.Or(cmp.Compare(b.score, a.score), cmp.Compare(a.pkg.PkgPath, b.pkg.PkgPath), compareLocations(a.symbol.Location, b.symbol.Location))
}

// plain reports whether vergo try can fill all of a value of type t. For a
// function without a model it has to, because nothing else shows that a rule
// about it makes sense.
func (d *drafter) plain(t types.Type, seen []types.Type) bool {
	if slices.Contains(seen, t) {
		return false
	}
	seen = append(seen, t)
	if name := types.TypeString(t, nil); name == "time.Time" {
		return true
	}
	switch u := t.Underlying().(type) {
	case *types.Basic:
		return d.generated(t, nil)
	case *types.Interface:
		return u.Empty() || isError(t)
	case *types.Array:
		return d.plain(u.Elem(), seen)
	case *types.Slice:
		return d.plain(u.Elem(), seen)
	case *types.Map:
		key, ok := u.Key().Underlying().(*types.Basic)
		return ok && key.Info()&(types.IsBoolean|types.IsInteger|types.IsString) != 0 && d.plain(u.Elem(), seen)
	case *types.Pointer:
		return len(seen) == 1 && isStruct(u.Elem()) && d.plain(u.Elem(), seen)
	case *types.Struct:
		if !d.generated(t, nil) {
			return false
		}
		for f := range u.Fields() {
			if !d.plain(f.Type(), seen) {
				return false
			}
		}
		return true
	}
	return false
}

// notNil writes the condition that leaves nil pointers out of a rule.
func (d *drafter) notNil() string {
	var missing []string
	for _, in := range d.inputs {
		if _, ok := in.typ.Underlying().(*types.Pointer); ok {
			missing = append(missing, in.name+" == nil")
		}
	}
	if len(missing) == 0 {
		return ""
	}
	return "if " + strings.Join(missing, " || ") + " {\nreturn true // not covered by this rule\n}\n"
}
