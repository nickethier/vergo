package core

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa/ssautil"
)

const blockerFixture = `package p

import "errors"

type Limiter struct {
	limit uint64
	names []string
	next  *Limiter
}

func (l *Limiter) Limit() uint64     { return l.limit }
func (l *Limiter) Over(n uint64) bool { return n > l.limit }
func (l *Limiter) Last() bool        { return l.next == nil }

type Version struct {
	major uint64
	pre   string
}

func (v Version) Major() uint64 { return v.major }
func (v Version) Pre() string   { return v.pre }

type Level uint8

func (l Level) High() bool { return l > 3 }

type Box[T any] struct{ value T }

func (b Box[T]) Get() T { return b.value }

func Apply(x uint64, f func(uint64) uint64) uint64 { return f(x) }

var errBig = errors.New("big")

func Check(x uint64) error {
	if x > 10 {
		return errBig
	}
	return nil
}

func Handles(x uint64) bool        { return Check(x) != nil }
func Accepts(err error) bool       { return err == nil }
func small(x uint64) error {
	if x < 3 {
		return errors.New("small")
	}
	return nil
}
func Same(x, y uint64) bool { return small(x) == small(y) }
func Carried(n uint64) error {
	var err error
	for n != 0 {
		if n == 7 {
			err = errors.New("seven")
		}
		n--
	}
	return err
}

func helper(x float64) bool { return x > 0 }
func Caller(x uint64, m map[string]bool, done chan int) bool {
	return helper(float64(x)) && m["a"]
}

func Plain(x uint64) bool { return x > 3 }
`

func fixtureBlockers(t *testing.T) (DiscoveryReport, map[string]DiscoveredSymbol) {
	t.Helper()
	t.Setenv("GOWORK", "off")
	t.Setenv("GOFLAGS", "")
	dir := t.TempDir()
	for name, source := range map[string]string{"go.mod": "module example.com/p\n\ngo 1.24.0\n", "p.go": blockerFixture} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(source), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	report, err := DiscoverBlockers(dir, "", "./...")
	if err != nil {
		t.Fatal(err)
	}
	symbols := map[string]DiscoveredSymbol{}
	for _, s := range report.Packages[0].Symbols {
		symbols[s.Selector] = s
	}
	plain, err := Discover(dir, "./...")
	if err != nil {
		t.Fatal(err)
	}
	for _, s := range plain.Packages[0].Symbols {
		listed := symbols[s.Selector]
		if s.Blockers != nil {
			t.Errorf("%s: Discover listed blockers", s.Selector)
		}
		if s.Status != listed.Status || s.FailedStage != listed.FailedStage || (s.Blocker == nil) != (listed.Blocker == nil) ||
			s.Blocker != nil && (s.Blocker.Message != listed.Blocker.Message || s.Blocker.Feature != listed.Blocker.Feature) {
			t.Errorf("%s: listing blockers changed the result", s.Selector)
		}
	}
	return report, symbols
}

func TestDiscoverBlockers(t *testing.T) {
	_, symbols := fixtureBlockers(t)
	for _, tc := range []struct {
		selector  string
		confirmed bool
		fixes     []Fix
	}{
		{"Limiter.Limit", true, []Fix{FixUntouchedFields}},
		// The compiler reports the shape once the fields are out of the way.
		{"Limiter.Over", false, []Fix{FixReceiverShape, FixUntouchedFields}},
		{"Limiter.Last", false, []Fix{FixUntouchedFields, Fix(FeaturePointer)}},
		{"Version.Major", true, []Fix{FixUntouchedFields}},
		{"Version.Pre", false, []Fix{FixRecordField}},
		{"Level.High", false, []Fix{FixScalarReceiver}},
		{"Box.Get", false, []Fix{FixGenericType}},
		{"Apply", false, []Fix{FixCallback}},
		{"Check", false, []Fix{Fix(FeatureGlobal)}},
		{"Handles", false, []Fix{Fix(FeatureGlobal)}},
		{"Accepts", false, []Fix{Fix(FeatureError)}},
		{"small", false, nil},
		{"Same", false, []Fix{Fix(FeatureError)}},
		{"Carried", false, []Fix{Fix(FeatureError)}},
		{"Caller", false, []Fix{Fix(FeatureChan), Fix(FeatureFloat), Fix(FeatureMap)}},
		{"Plain", false, nil},
	} {
		s, ok := symbols[tc.selector]
		if !ok {
			t.Errorf("missing %s", tc.selector)
			continue
		}
		var fixes []Fix
		confirmed := false
		for _, b := range s.Blockers {
			fixes = append(fixes, b.Fix)
			confirmed = confirmed || b.Confirmed
			if b.Message == "" || b.Source == "" {
				t.Errorf("%s: incomplete blocker %+v", tc.selector, b)
			}
		}
		slices.Sort(fixes)
		fixes = slices.Compact(fixes)
		want := slices.Sorted(slices.Values(tc.fixes))
		if !slices.Equal(fixes, want) || confirmed != tc.confirmed {
			t.Errorf("%s: got %v (confirmed %v), want %v (confirmed %v)\n%+v", tc.selector, fixes, confirmed, want, tc.confirmed, s.Blockers)
		}
	}
	via := slices.ContainsFunc(symbols["Caller"].Blockers, func(b Blocker) bool { return strings.HasSuffix(b.Via, ".helper") })
	if !via {
		t.Errorf("Caller does not name helper: %+v", symbols["Caller"].Blockers)
	}
}

// The audit must not blame a construct that the compiler accepts in general.
// When this fails after a change that widens what the compiler accepts, relax
// the matching rule in blockers.go. The partly supported constructs listed here
// are reported on purpose in functions that the compiler rejects.
func TestAuditAcceptsSupportedProbes(t *testing.T) {
	t.Setenv("GOWORK", "off")
	t.Setenv("GOFLAGS", "")
	dir, err := filepath.Abs("../../testdata/spec")
	if err != nil {
		t.Fatal(err)
	}
	report, err := Discover(dir, "./...")
	if err != nil {
		t.Fatal(err)
	}
	cfg := packageConfig(dir)
	cfg.Mode = packages.LoadAllSyntax | packages.NeedModule
	ps, err := packages.Load(&cfg, "./...")
	if err != nil || len(ps) != 1 || len(report.Packages) != 1 {
		t.Fatal(err, len(ps), len(report.Packages))
	}
	prog, src := ssautil.AllPackages(ps, 0)
	a := newAuditor(dir, prog, ps)
	partial := []Fix{
		Fix(FeatureInterface), Fix(FeatureInterfaceCall), Fix(FeatureClosure), FixCallback,
		Fix(FeatureRecursion), Fix(FeatureMap), Fix(FeatureRangeMap),
	}
	accepted := 0
	for _, s := range report.Packages[0].Symbols {
		if s.Status != discoveryCandidate {
			continue
		}
		accepted++
		f := entryFunction(src[0], s.Selector)
		if list := a.reachable(f); len(list) != 0 {
			t.Errorf("%s is accepted, but has blockers %+v", s.Selector, list)
		}
		var audit functionAudit
		a.inspect(f, &audit)
		for _, b := range audit.blockers {
			if slices.Contains(partial, b.Fix) {
				continue
			}
			t.Errorf("%s is accepted, but the audit reports %s: %s", s.Selector, b.Fix, b.Message)
		}
	}
	if accepted == 0 {
		t.Fatal("no accepted probes")
	}
}
