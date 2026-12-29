package core

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"go/ast"
	"go/constant"
	"go/parser"
	"go/token"
	"go/types"
	"slices"
	"strconv"
	"strings"
	"unicode/utf8"

	"golang.org/x/tools/go/ssa"
)

// strings.IndexAny and the functions like it choose among searches in assembly,
// tables of bits and a plain loop, by the lengths of their arguments. All give
// the first or last character of the text that is also in the set. A copy calls
// one of the functions below instead, which only have the loop. Characters that
// are not UTF-8 count as utf8.RuneError, in the text and in the set. A named
// assumption, setTrust, says that the results are the same.

const setStand = "vergoSet"

// setSearches are the functions, with hashes of their bodies in the Go releases
// that these loops were compared with: 1.27, then 1.26 where it differs.
var setSearches = map[string][]string{
	"strings.IndexAny":     {"229ae2a6b53760b3", "b9db256da710eb1f"},
	"strings.LastIndexAny": {"357d980fb89b5641", "9ddf2f7f1e8d8479"},
	"strings.ContainsAny":  {"8269b9fc1b8fb02d"},
	"bytes.IndexAny":       {"92296477468f050f", "1ee42d1af0d681dc"},
	"bytes.LastIndexAny":   {"aea9b127aa8687dc", "671f60b291965c92"},
	"bytes.ContainsAny":    {"c0d7f4b4afda044c"},
}

// maxSet is the largest number of terms in the condition for a constant set.
const maxSet = 32

// isSetStand reports whether f stands for one of these functions.
func isSetStand(f *ssa.Function) bool {
	return f.Pkg != nil && inStrings(f.Pkg.Pkg) && strings.HasPrefix(f.Name(), setStand)
}

// setSearch copies a call of one of these functions, or returns nil.
func (u *copyUnit) setSearch(x *ast.CallExpr) ast.Expr {
	info := u.src.info
	f := staticFunction(info, callee(x))
	if !searchesSet(info, x) {
		return nil
	}
	_, decl := u.c.table.declaration(f)
	if decl == nil || !slices.Contains(setSearches[f.FullName()], bodyHash(decl.Body)) {
		u.fail(x.Pos(), f.FullName()+" of this Go release")
	}
	args := x.Args
	var set *string
	if v := info.Types[x.Args[1]].Value; v != nil && v.Kind() == constant.String {
		if s := constant.StringVal(v); setCondition(s) != "" {
			set, args = &s, args[:1]
		}
	}
	stand, err := u.c.table.setFunction(u.c.fset, f, set)
	if err != nil {
		u.fail(x.Pos(), f.FullName()+": "+err.Error())
	}
	fn, out, _ := u.bindCopy(&functionValue{code: u.c.declared(stand, nil, nil, x.Pos())}, &ast.CallExpr{Fun: x.Fun, Lparen: x.Lparen, Args: args, Rparen: x.Rparen})
	call := &ast.CallExpr{Fun: fn, Lparen: x.Lparen, Args: out, Rparen: x.Rparen}
	u.retype(x, call)
	return call
}

// searchesSet reports whether x calls one of these functions. Go's own code has a
// model in some of them for a set of one ASCII character.
func searchesSet(info *types.Info, x *ast.CallExpr) bool {
	f := staticFunction(info, callee(x))
	if f == nil || setSearches[f.FullName()] == nil || len(x.Args) != 2 {
		return false
	}
	v := info.Types[x.Args[1]].Value
	if v == nil || v.Kind() != constant.String {
		return true
	}
	switch f.FullName() {
	case "strings.IndexAny", "strings.ContainsAny", "bytes.LastIndexAny":
		s := constant.StringVal(v)
		return len(s) > 1 || len(s) == 1 && s[0] >= utf8.RuneSelf
	}
	return true
}

func bodyHash(body *ast.BlockStmt) string {
	sum := sha256.Sum256([]byte(sourceKey(body)))
	return hex.EncodeToString(sum[:8])
}

// setCondition writes c is in set as a condition, with one term for characters
// that follow each other. It is empty if there are too many.
func setCondition(set string) string {
	if set == "" {
		return "false"
	}
	members := []rune(set) // Bytes that are not UTF-8 become utf8.RuneError.
	slices.Sort(members)
	members = slices.Compact(members)
	var terms []string
	for i := 0; i < len(members); {
		j := i
		for j+1 < len(members) && members[j+1] == members[j]+1 {
			j++
		}
		switch low, high := members[i], members[j]; {
		case j-i < 2:
			for ; i <= j; i++ {
				terms = append(terms, "c == "+strconv.Itoa(int(members[i])))
			}
		default:
			terms = append(terms, fmt.Sprintf("%d <= c && c <= %d", low, high))
		}
		i = j + 1
	}
	if len(terms) > maxSet {
		return ""
	}
	return strings.Join(terms, " || ")
}

// setFunction makes the loop for f, a function of setSearches. The set is nil if
// it is not a constant that fits in a condition.
func (t *sourceTable) setFunction(fset *token.FileSet, f *types.Func, set *string) (*types.Func, error) {
	key := f.FullName()
	if set != nil {
		key += " " + *set
	}
	if out := t.sets[key]; out != nil {
		return out, nil
	}
	// The name must not depend on what else was copied before.
	sum := sha256.Sum256([]byte(key))
	name := setStand + hex.EncodeToString(sum[:4])
	file, err := parser.ParseFile(fset, "vergo-set.go", setSource(f, set, name), parser.SkipObjectResolution)
	if err != nil {
		return nil, err
	}
	imports := packageImporter{}
	for _, p := range f.Pkg().Imports() {
		imports[p.Path()] = p
	}
	info := newInfo()
	pkg, err := (&types.Config{Importer: imports}).Check(f.Pkg().Path(), fset, []*ast.File{file}, info)
	if err != nil {
		return nil, err
	}
	t.packages[pkg] = &packageSource{info: info, syntax: []*ast.File{file}}
	if t.sets == nil {
		t.sets = map[string]*types.Func{}
	}
	t.sets[key] = pkg.Scope().Lookup(name).(*types.Func)
	return t.sets[key], nil
}

func setSource(f *types.Func, set *string, name string) string {
	text, params, result := "string", "", "int"
	found, missing := "i", "-1"
	if inBytes := f.Pkg().Path() == "bytes"; inBytes {
		text = "[]byte"
	}
	if f.Name() == "ContainsAny" {
		result, found, missing = "bool", "true", "false"
	}
	ascii := set != nil && !strings.ContainsFunc(*set, func(r rune) bool { return r >= utf8.RuneSelf })
	test := "if x == c {\n\t\t\t\treturn " + found + "\n\t\t\t}"
	if set != nil {
		test = "if " + setCondition(*set) + " {\n\t\t\treturn " + found + "\n\t\t}"
	} else {
		params = ", set string"
		test = "for _, x := range set {\n\t\t\t" + test + "\n\t\t}"
	}
	// No byte of a longer character is below utf8.RuneSelf, so a loop over the
	// bytes finds the same characters.
	loop, imports := "", ""
	back := f.Name() == "LastIndexAny"
	switch {
	case ascii && back:
		loop = "for i := len(s) - 1; i >= 0; i-- {\n\t\tc := s[i]"
	case ascii:
		loop = "for i := 0; i < len(s); i++ {\n\t\tc := s[i]"
	case back:
		imports = "import \"unicode/utf8\"\n"
		decode := "utf8.DecodeLastRuneInString"
		if text != "string" {
			decode = "utf8.DecodeLastRune"
		}
		loop = "for i := len(s); i > 0; {\n\t\tc, size := " + decode + "(s[:i])\n\t\ti -= size"
	case text != "string":
		imports = "import \"unicode/utf8\"\n"
		loop = "for i, size := 0, 0; i < len(s); i += size {\n\t\tvar c rune\n\t\tc, size = utf8.DecodeRune(s[i:])"
	case found == "true":
		loop = "for _, c := range s {"
	default:
		loop = "for i, c := range s {"
	}
	if set != nil && *set == "" {
		return fmt.Sprintf("package %s\n\nfunc %s(s %s) %s { return %s }\n", f.Pkg().Name(), name, text, result, missing)
	}
	return fmt.Sprintf("package %s\n%s\nfunc %s(s %s%s) %s {\n\t%s\n\t\t%s\n\t}\n\treturn %s\n}\n",
		f.Pkg().Name(), imports, name, text, params, result, loop, test, missing)
}
