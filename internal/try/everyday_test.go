package try

import (
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/core"
)

// Each rule in everydayRules is false in a way that is easy to write by
// mistake. Its failing input has parts that depend on each other or on the
// constants in the code, so independent random values seldom find it.
const everydayCode = `package pay

import (
	"slices"
	"strings"
	"time"
)

func Path(bucket, dir, file string) string { return bucket + "/" + dir + "/" + file }

type Route struct{ Host, Path string }

func (r Route) Key() string { return r.Host + "|" + r.Path }

func Label(a, b string) string { return a + b }

func Row(cells []string) string { return strings.Join(cells, ",") }

func StripScheme(s string) string { return strings.TrimPrefix(s, "https://") }

func OrderRef(s string) string {
	if !strings.HasPrefix(s, "order-") || !strings.HasSuffix(s, "-eu") {
		return "none"
	}
	return s[len("order-") : len(s)-len("-eu")]
}

func Slug(s string) string { return strings.ToLower(strings.ToUpper(s)) }

func Email(s string) string { return strings.ToLower(strings.TrimSpace(s)) }

func Host(address string) string {
	_, host, _ := strings.Cut(address, "@")
	return host
}

func Shipping(weight, cents int) int {
	if weight <= 2500 && cents >= 7500 {
		return 0
	}
	return 499
}

type Address struct {
	Name, Street, City, Zip string
	Floor                   int
}

func (a Address) Same(b Address) bool {
	return a.Name == b.Name && a.Street == b.Street && a.City == b.City && a.Zip == b.Zip
}

func Bulk(price float64) float64 {
	if price > 249.95 {
		return price * 0.9
	}
	return price
}

func Median(sorted []int) int {
	if len(sorted) > 8 {
		return sorted[len(sorted)/2+1]
	}
	return sorted[len(sorted)/2]
}

func Test(vars map[string]string) bool {
	return !(vars["REGION"] == "eu-west" && vars["TIER"] == "prod")
}

type Member struct{ ID string }

func Remove(members []Member, id string) []Member {
	i := slices.Index(members, Member{id})
	if i < 0 {
		return members
	}
	return slices.Delete(members, i, i+1)
}

func HoldTime(s string) time.Duration {
	d, _ := time.ParseDuration(s)
	return d
}

func Weigh(xs []uint8) (n int) {
	for _, x := range xs {
		n += int(x)
	}
	return n
}
`

const everydayRules = `package pay_test

import (
	"slices"
	"strings"

	"example.org/pay"
)

func RulePathsDiffer(a, b, c, d, e, f string) bool {
	return a == d && b == e && c == f || pay.Path(a, b, c) != pay.Path(d, e, f)
}
func RuleRoutesDiffer(a, b pay.Route) bool { return a == b || a.Key() != b.Key() }
func RuleLabelsDiffer(a, b, c, d string) bool {
	return a == "" || b == "" || c == "" || d == "" || a == c && b == d || pay.Label(a, b) != pay.Label(c, d)
}
func RuleRowsDiffer(a, b []string) bool {
	return len(a) == 0 || len(b) == 0 || slices.Equal(a, b) || pay.Row(a) != pay.Row(b)
}
func RuleStripTwice(s string) bool {
	return pay.StripScheme(pay.StripScheme(s)) == pay.StripScheme(s)
}
func RuleOrderRef(s string) bool { return pay.OrderRef(s) != "" }
func RuleEmailsDiffer(a, b string) bool {
	return a == b || len(a) < 3 || len(b) < 3 || pay.Email(a) != pay.Email(b)
}
func RuleSlugIgnoresCase(s string) bool { return pay.Slug(s) == strings.ToLower(s) }
func RuleHost(address string) bool { return !strings.Contains(pay.Host(address), "@") }
func RuleShipping(weight, cents int) bool {
	return pay.Shipping(weight, cents) != 0 || weight < 2500 || cents > 7500
}
func RuleSame(a, b pay.Address) bool { return a.Same(b) == (a == b) }
func RuleBulk(price float64) bool {
	return !(price >= 249.95 && price < 1e6) || pay.Bulk(price) < price
}
func RuleMedian(xs []int) bool {
	return len(xs) == 0 || !slices.IsSorted(xs) || pay.Median(xs) == xs[len(xs)/2]
}
func RuleTest(vars map[string]string) bool { return pay.Test(vars) }
func RuleRemoved(members []pay.Member, id string) bool {
	return !slices.Contains(pay.Remove(members, id), pay.Member{ID: id})
}
func RuleHoldTime(s string) bool { return pay.HoldTime(s) >= 0 }
func RuleWeigh(xs, ys []uint8) bool {
	return len(xs) != len(ys) || slices.Equal(xs, ys) || pay.Weigh(xs) != pay.Weigh(ys)
}
`

func TestEverydayRules(t *testing.T) {
	dir := setup(t, map[string]string{
		"pay.go": everydayCode, "shape.go": "package pay\n", "pay_test.go": "package pay\n", "fail_test.go": "package pay\n", "external_test.go": everydayRules,
		"go.mod": "module example.org/pay\n\ngo 1.21\n",
	})
	found, constants, err := core.FindRules(dir, nil, ".")
	if err != nil {
		t.Fatal(err)
	}
	if len(found.Rules) != 17 {
		t.Fatalf("found %d rules", len(found.Rules))
	}
	search := func(seed uint64) map[string]string {
		results, err := Run(t.Context(), dir, found.Rules, constants["example.org/pay"], Options{Tries: 10000, Seed: seed, Budget: 5 * time.Second})
		if err != nil {
			t.Fatal(err)
		}
		calls := map[string]string{}
		for _, r := range results {
			if r.Status != Broken || r.Failure.Unrepeatable {
				t.Errorf("seed %d: %s: %s %s", seed, r.Name, r.Status, r.Message)
				continue
			}
			calls[r.Name] = r.Call()
		}
		return calls
	}
	calls := search(42)
	for name, want := range map[string]string{
		"RuleStripTwice": `RuleStripTwice(s="https://https://")`,
		"RuleOrderRef":   `RuleOrderRef(s="order-eu")`,
		"RuleHoldTime":   `RuleHoldTime(s="-3m")`,
		"RuleHost":       `RuleHost(address="@@")`,
		"RuleShipping":   "RuleShipping(weight=2500, cents=7500)",
		"RuleBulk":       "RuleBulk(price=249.95)",
		"RuleMedian":     "RuleMedian(xs=[]int{0, 0, 0, 0, 0, 1, 1, 1, 1})",
		"RuleTest":       `RuleTest(vars=map[string]string{"REGION": "eu-west", "TIER": "prod"})`,
		"RuleRemoved":    `RuleRemoved(members=[]pay.Member{pay.Member{}, pay.Member{}}, id="")`,
	} {
		if calls[name] != want {
			t.Errorf("%s: %s, want %s", name, calls[name], want)
		}
	}
	// These have more than one simplest input, all of them this short.
	for name, most := range map[string]int{
		"RulePathsDiffer":     len(`RulePathsDiffer(a="", b="/", c="", d="/", e="", f="")`),
		"RuleRoutesDiffer":    len(`RuleRoutesDiffer(a=pay.Route{Host: "|"}, b=pay.Route{Path: "|"})`),
		"RuleLabelsDiffer":    len(`RuleLabelsDiffer(a="a", b="aa", c="aa", d="a")`),
		"RuleRowsDiffer":      len(`RuleRowsDiffer(a=[]string{",", ""}, b=[]string{"", ","})`),
		"RuleSlugIgnoresCase": len(`RuleSlugIgnoresCase(s="\u212a")`),
		"RuleWeigh":           len("RuleWeigh(xs=[]uint8{0, 1}, ys=[]uint8{1, 0})"),
	} {
		if len(calls[name]) > most {
			t.Errorf("%s is not simple: %s", name, calls[name])
		}
	}
	for name, again := range search(42) {
		if again != calls[name] {
			t.Errorf("the same seed gave %s and %s", calls[name], again)
		}
	}
	search(1)
}
