package core

import (
	"go/ast"
	"go/types"
	"maps"
	"os"
	"path/filepath"
	"reflect"
	"slices"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
)

// An interface with an unexported method can only hold types that get this
// method from the package that declares it. Vergo then lists the types there,
// and a method call becomes a choice between them.
//
// Another package can still get the method by embedding one of these types, and
// then replace the other methods. It needs a name for the type to do so. If no
// exported name leads to a type with the method, the list is therefore complete.
// reflect makes no types with unexported methods. Otherwise Vergo trusts that
// nobody does this, says so, and looks for such a type in the module. It does so
// only for a function that it cannot model without.

const (
	SealedInterfacesAssumptionKey  = "sealed_interfaces"
	SealedInterfacesAssumption     = "The Kinds of some interfaces are complete: no value has a Kind besides nil and the listed types. Vergo checked that no other package can add a type to them. Each has an unexported method, and no exported name in its package leads to a type with this method. A type that only a test build adds counts only if the tests are part of the checked package."
	TrustedInterfacesAssumptionKey = "trusted_interfaces"
	TrustedInterfacesAssumption    = "Only the package that declares an interface with an unexported method has types that implement it. So no value of the interface has a Kind besides nil and the listed types. Go still lets another package embed one of the types and replace its other methods. Vergo looked for this in the packages of your module, without their tests, and found none."
)

// maxSealed bounds how many types one method call chooses between.
const maxSealed = 64

// sealedInterface is what Vergo knows about the types behind an interface.
type sealedInterface struct {
	types   []types.Type
	listed  bool   // types are all types of the package
	closed  bool   // No other package can add a type.
	foreign string // a type that another package adds
}

// sealedTypes finds the types that a value of interface t can have. Only if trust
// is set, it looks for types in other packages.
func (s *sourceTable) sealedTypes(t types.Type, trust bool) sealedInterface {
	var best sealedInterface
	named, ok := types.Unalias(t).(*types.Named)
	if s == nil || !ok || named.TypeParams().Len() != 0 || named.TypeArgs().Len() != 0 {
		return best
	}
	iface, ok := named.Underlying().(*types.Interface)
	if !ok {
		return best
	}
	for m := range iface.Methods() {
		if m.Exported() {
			continue
		}
		if found := s.implementers(iface, m); found.closed {
			return found
		} else if found.listed && !best.listed {
			best = found
			if trust {
				best.foreign = s.foreignType(m)
			}
		}
	}
	return best
}

// hasMethod reports whether t or a pointer to it has the unexported method m.
func hasMethod(t types.Type, m *types.Func) bool {
	return types.NewMethodSet(t).Lookup(m.Pkg(), m.Name()) != nil || types.NewMethodSet(types.NewPointer(t)).Lookup(m.Pkg(), m.Name()) != nil
}

// implementers lists the types with the methods of iface in the package of its
// unexported method m. It fails if one of them cannot be listed. The search goes
// through the whole package, so the table keeps the answer for the other
// functions of the program.
func (s *sourceTable) implementers(iface *types.Interface, m *types.Func) sealedInterface {
	key := sealedMethod{iface, m}
	found, ok := s.sealed[key]
	if !ok {
		found = s.findImplementers(iface, m)
		s.sealed[key] = found
	}
	return found
}

// sealedMethod is an interface and one of its unexported methods.
type sealedMethod struct {
	iface  *types.Interface
	method *types.Func
}

func (s *sourceTable) findImplementers(iface *types.Interface, m *types.Func) (found sealedInterface) {
	src := s.packages[m.Pkg()]
	if src == nil {
		return found
	}
	scope := m.Pkg().Scope()
	exported := false
	for _, name := range scope.Names() {
		obj, ok := scope.Lookup(name).(*types.TypeName)
		if !ok || !hasMethod(obj.Type(), m) {
			continue
		}
		exported = exported || obj.Exported()
		if obj.IsAlias() || types.IsInterface(obj.Type()) {
			continue // otherTypes finds a struct behind an alias.
		}
		if named, ok := obj.Type().(*types.Named); !ok || named.TypeParams().Len() != 0 {
			return found
		}
		for _, t := range []types.Type{obj.Type(), types.NewPointer(obj.Type())} {
			if types.Implements(t, iface) {
				found.types = append(found.types, t)
			}
		}
	}
	found.listed = len(found.types) <= maxSealed && otherTypes(src.info, src.syntax, scope, m) == ""
	found.closed = found.listed && !exported
	return found
}

// otherTypes returns a type with method m that is not declared in scope, or "". A type
// inside a function, or a struct without a name, can get the method from a
// field.
func otherTypes(info *types.Info, files []*ast.File, scope *types.Scope, m *types.Func) (other string) {
	known := map[ast.Expr]bool{}
	for _, file := range files {
		ast.Inspect(file, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.TypeSpec:
				obj, ok := info.Defs[n.Name].(*types.TypeName)
				if !ok {
					other = n.Name.Name
				} else if !obj.IsAlias() {
					known[ast.Unparen(n.Type)] = true
					if obj.Parent() != scope && !types.IsInterface(obj.Type()) && hasMethod(obj.Type(), m) {
						other = types.TypeString(obj.Type(), nil)
					}
				}
			case *ast.StructType:
				if t := info.TypeOf(n); !known[n] && (t == nil || hasMethod(t, m)) {
					other = "a struct without a name"
				}
			}
			return other == ""
		})
	}
	return other
}

// foreignType looks in the other packages of the module for a type that gets the
// unexported method m from a field. It returns "" if there is none.
func (s *sourceTable) foreignType(m *types.Func) string {
	key := m.Pkg().Path() + "." + m.Name()
	if found, ok := s.foreign[key]; ok {
		return found
	}
	s.loadModule()
	found := ""
	if s.moduleErr != nil {
		found = "a package that Vergo could not load"
	}
	for _, p := range s.module {
		if found == "" && p.PkgPath != m.Pkg().Path() && p.TypesInfo != nil {
			found = otherTypes(p.TypesInfo, p.Syntax, nil, m)
		}
	}
	s.foreign[key] = found
	return found
}

// moduleRoot returns the directory of the go.mod file for dir.
func moduleRoot(dir string) string {
	root, err := filepath.Abs(dir)
	if err != nil {
		return dir
	}
	for at := root; ; at = filepath.Dir(at) {
		if _, err := os.Stat(filepath.Join(at, "go.mod")); err == nil {
			return at
		}
		if at == filepath.Dir(at) {
			return dir
		}
	}
}

// sealedStep prepares a method call on x, which holds one of a complete list of
// types. Unless the path knows the type, the path splits, and each side comes
// back to the call. The result is nil once the call has one target.
func (l *lowering) sealedStep(b *ssa.BasicBlock, j int, c *ssa.Call, x *Expr, env bindings, checks []*Expr, stores []ReceiverStore) (*Node, error) {
	var cond *Expr
	kind, held := l.heldType(l.resolve(c.Call.Value.Type()), x)
	if kind == 0 {
		n := 0
		for {
			if _, known := l.knownKind(x, n); !known {
				break
			}
			n++
		}
		cond = kindTest(l.field(x, variantKind), n)
	} else {
		p := l.held(x, kind)
		if _, follow := variantMethod(l.f.Prog, held, c.Call.Method); !follow || p == nil {
			return nil, nil
		}
		cond = l.field(p, pointerFlag)
		if nonNil(l.facts, cond) {
			return nil, nil
		}
		if cond.Op == "const" || slices.ContainsFunc(l.facts, func(f errorFact) bool { return !f.nonNil && reflect.DeepEqual(f.flag, cond) }) {
			n := &Node{Kind: "panic", Checks: checks, ReceiverStores: stores}
			l.p.locations.exits[n] = l.site(c)
			return n, nil
		}
	}
	if !l.work.charge(1+len(b.Instrs)-j, maxIRSize) {
		return nil, l.fail(c, "excessive path expansion").because(errLimit)
	}
	return walkBranch(&Node{Checks: checks, ReceiverStores: stores}, cond, env, maps.Clone[bindings], func(path bindings, edge int) (*Node, error) {
		facts := l.facts
		defer func() { l.facts = facts }()
		l.facts = learnPointer(facts, cond, edge == 0)
		return l.walkTail(b, j, path, nil, nil)
	})
}

func (s *sourceTable) loadModule() {
	if s.module == nil {
		cfg := s.config
		cfg.Mode, cfg.Tests, cfg.Dir = packages.LoadSyntax, false, moduleRoot(cfg.Dir)
		if s.module, s.moduleErr = packages.Load(&cfg, "./..."); s.module == nil {
			s.module = []*packages.Package{}
		}
	}
}
