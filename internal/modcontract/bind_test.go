package modcontract

import (
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"testing"
)

func TestResolve(t *testing.T) {
	check := func(path, source string) *types.Scope {
		t.Helper()
		fs := token.NewFileSet()
		f, err := parser.ParseFile(fs, path+".go", source, 0)
		if err != nil {
			t.Fatal(err)
		}
		p, err := new(types.Config).Check(path, fs, []*ast.File{f}, nil)
		if err != nil {
			t.Fatal(err)
		}
		return p.Scope()
	}
	pkg := check("quota", `package quota
 type C struct{}
 type Count uint64
 type Alias = uint64
 func Remaining(uint64) uint64
 func private(uint64) uint64
 func ContractRemaining(C, uint64, Alias)
 func Contractprivate(C, uint64, uint64)
 func Contract(C, uint64, uint64)
 func ContractRenamed(C, uint64, uint64)
 func Contract_Remaining(C, uint64, uint64)
 func ContractMismatch(C, Count, uint64)
 func ContractShort(C, uint64)
 func ContractWrong(struct{}, uint64, uint64)
 func ContractResult(C, uint64, uint64) bool
 func ContractMethod(C, *Account, int, bool, error)
 type Account struct{}
 func (*Account) Check(int) (bool,error)
 var Value func(uint64) uint64
 func ContractValue(C, uint64, uint64)
 `)
	other := check("other", "package other; func Available(uint64) uint64; func Wrong(bool) uint64")
	external := other.Lookup("Available").(*types.Func)
	method := pkg.Lookup("Account").Type().(*types.Named).Method(0)
	for _, tc := range []struct {
		name           string
		explicit, want *types.Func
	}{
		{"ContractRemaining", nil, pkg.Lookup("Remaining").(*types.Func)},
		{"Contractprivate", nil, pkg.Lookup("private").(*types.Func)},
		{"ContractRemaining", external, external},
		{"ContractRemaining", other.Lookup("Wrong").(*types.Func), nil},
		{"Contract", external, external},
		{"Contract", nil, nil},
		{"ContractRenamed", external, external},
		{"ContractRenamed", nil, nil},
		{"Contract_Remaining", external, nil},
		{"ContractMismatch", external, nil},
		{"ContractShort", external, nil},
		{"ContractWrong", external, nil},
		{"ContractResult", external, nil},
		{"ContractMethod", method, method},
		{"ContractValue", nil, nil},
	} {
		t.Run(tc.name, func(t *testing.T) {
			got, err := Resolve(Binding{Declaration: pkg.Lookup(tc.name).(*types.Func), Explicit: tc.explicit, Context: pkg.Lookup("C").Type()})
			if got != tc.want || (err != nil) != (tc.want == nil) {
				t.Fatalf("got %v, %v; want %v", got, err, tc.want)
			}
		})
	}
}
