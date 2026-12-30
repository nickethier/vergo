package core_test

import (
	"go/ast"
	"go/parser"
	"go/token"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

// The package orders of internal/hunt/testdata compares models of loops that fill
// maps and sorted lists with compiled Go. The result of these depends on the order
// of the visits, or on another name of the map.
func TestOrderLeaks(t *testing.T) {
	const dir = "testdata/orderleaks"
	file, err := parser.ParseFile(token.NewFileSet(), dir+"/leaks.go", nil, 0)
	if err != nil {
		t.Fatal(err)
	}
	refused := 0
	for _, d := range file.Decls {
		f, ok := d.(*ast.FuncDecl)
		if !ok || !f.Name.IsExported() {
			continue
		}
		refused++
		if _, err := core.Load(dir, ".", f.Name.Name); err == nil {
			t.Errorf("%s: Vergo has a model", f.Name)
		}
	}
	if refused < 30 {
		t.Fatalf("%d functions", refused)
	}
}

// Loops over a parameter whose order makes a difference stay refused in a rule,
// which can call the function twice or give it a map of its own.
func TestOrderLeaksInRules(t *testing.T) {
	dir := writeFixture(t, map[string]string{"go.mod": "module example.com/shop\n\ngo 1.26\n", "shop.go": orderShop, "shop_test.go": orderRules})
	found, _, err := core.LoadRules(dir, nil)
	if err != nil {
		t.Fatal(err)
	}
	if len(found.Rules) != strings.Count(orderRules, "\nfunc Rule") {
		t.Fatalf("%d rules", len(found.Rules))
	}
	for _, r := range found.Rules {
		if accepted := r.Program != nil; accepted == strings.HasPrefix(r.Name, "RuleLeak") {
			t.Errorf("%s: accepted is %v", r.Name, accepted)
		}
	}
}

const orderShop = `package shop

import (
	"sort"
	"strings"
)

func Total(m map[string]int) int {
	n := 0
	for _, v := range m {
		n += v
	}
	return n
}

func First(m map[string]int) string {
	for k := range m {
		return k
	}
	return ""
}

func Alternate(m map[string]int) int {
	n := 0
	for _, v := range m {
		n = v - n
	}
	return n
}

func Lower(m map[string]int) map[string]int {
	out := map[string]int{}
	for k, v := range m {
		out[strings.ToLower(k)] = v
	}
	return out
}

func Names(m map[string]int) []string {
	keys := make([]string, len(m))
	i := 0
	for k := range m {
		keys[i] = k
		i++
	}
	sort.Strings(keys)
	return keys
}

func Unsorted(m map[string]int) []string {
	keys := make([]string, len(m))
	i := 0
	for k := range m {
		keys[i] = k
		i++
	}
	return keys
}

func Changed(m map[string]int, ks []string) int {
	m = map[string]int{}
	for i, k := range ks {
		m[k] = i
	}
	n := 0
	for _, v := range m {
		n = v - n
	}
	return n
}
`

const orderRules = `package shop

func RuleTotal(m map[string]int) bool          { return Total(m) == Total(m) }
func RuleOwnTotal(a, b string) bool            { return Total(map[string]int{a: 1, b: 2}) > 0 }
func RuleNames(m map[string]int) bool          { return len(Names(m)) == len(Names(m)) }
func RuleOwnNames(a, b string) bool            { return len(Names(map[string]int{a: 1, b: 2})) > 0 }
func RuleLeakFirst(m map[string]int) bool      { return First(m) == First(m) }
func RuleLeakOwnFirst(a, b string) bool        { return First(map[string]int{a: 1, b: 2}) == a }
func RuleLeakAlternate(m map[string]int) bool  { return Alternate(m) == Alternate(m) }
func RuleLeakLower(m map[string]int) bool      { return Lower(m)["a"] == Lower(m)["a"] }
func RuleLeakOwnLower(a, b string) bool        { return Lower(map[string]int{a: 1, b: 2})[a] == 1 }
func RuleLeakUnsorted(a, b string) bool        { return Unsorted(map[string]int{a: 1, b: 2})[0] == a }
func RuleLeakChanged(m map[string]int, a, b string) bool { return Changed(m, []string{a, b}) == 1 }
`
