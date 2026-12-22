package main

import (
	"cmp"
	"fmt"
	"maps"
	"slices"
	"strings"

	"github.com/nickethier/vergo/internal/core"
)

type moduleResult struct {
	module
	accepted int
	blocked  []blockedFunction
}

type blockedFunction struct {
	module string
	name   string
	first  core.Feature
	fixes  map[core.Fix]bool
	// confirmed means the compiler accepted the function with its only
	// blocker lifted.
	confirmed bool
	// extracted means the signature passed, so the compiler reached the body.
	extracted bool
	// hidden means the compiler rejected the body and the audit found nothing.
	hidden bool
}

func summarize(m module, report core.DiscoveryReport) moduleResult {
	out := moduleResult{module: m, accepted: report.Stats.Candidates}
	for _, p := range report.Packages {
		for _, s := range p.Symbols {
			if s.Blocker == nil {
				continue
			}
			f := blockedFunction{module: m.Path, name: s.QualifiedName, first: s.Blocker.Feature, fixes: map[core.Fix]bool{}, extracted: s.FailedStage != "signature"}
			f.hidden = f.extracted
			for _, b := range s.Blockers {
				f.fixes[b.Fix] = true
				f.confirmed = f.confirmed || b.Confirmed
				if b.Source != "compiler" {
					f.hidden = false
				}
			}
			out.blocked = append(out.blocked, f)
		}
	}
	return out
}

// bundle is a set of fixes that would be built as one piece of work.
type bundle struct {
	name  string
	fixes []core.Fix
}

var (
	errorBundle    = bundle{"Errors: `error` parameters and fields, custom error types, and `fmt.Errorf`", []core.Fix{core.Fix(core.FeatureError), core.FixErrorConstructor}}
	untouched      = bundle{"Receivers: skip unsupported fields the method never touches", []core.Fix{core.FixUntouchedFields}}
	receiverBundle = bundle{"Receivers: also string, array and slice fields, and pointer methods of any shape",
		[]core.Fix{core.FixUntouchedFields, core.FixRecordField, core.FixReceiverShape}}
	scalarBundle   = bundle{"Receivers: methods on named scalars", []core.Fix{core.FixScalarReceiver}}
	genericBundle  = bundle{"Generic receivers, types and calls", []core.Fix{core.FixGenericType, core.Fix(core.FeatureGeneric)}}
	callbackParams = bundle{"Callback parameters", []core.Fix{core.FixCallback}}
	closureBundle  = bundle{"Callback parameters and all other function values", []core.Fix{core.FixCallback, core.Fix(core.FeatureClosure)}}
	pointerBundle  = bundle{"Pointers", []core.Fix{core.Fix(core.FeaturePointer)}}
	bundles        = []bundle{errorBundle, untouched, receiverBundle, scalarBundle, genericBundle, callbackParams, closureBundle, pointerBundle}
)

// unlocked counts the functions whose every blocker is in the fixed set.
func unlocked(functions []blockedFunction, fixed map[core.Fix]bool) int {
	n := 0
	for _, f := range functions {
		if covers(fixed, f.fixes) {
			n++
		}
	}
	return n
}

func covers(fixed, needed map[core.Fix]bool) bool {
	for fix := range needed {
		if !fixed[fix] {
			return false
		}
	}
	return true
}

func set(fixes ...core.Fix) map[core.Fix]bool {
	out := map[core.Fix]bool{}
	for _, f := range fixes {
		out[f] = true
	}
	return out
}

func union(a, b map[core.Fix]bool) map[core.Fix]bool {
	out := maps.Clone(a)
	maps.Copy(out, b)
	return out
}

type step struct {
	fixes []core.Fix
	total int
}

// greedy orders fixes by how many functions each unlocks after the ones before
// it. Most functions need several fixes, so it also considers pairs, and picks
// the choice with the most functions per fix.
func greedy(functions []blockedFunction, steps int) []step {
	all := map[core.Fix]bool{}
	for _, f := range functions {
		maps.Copy(all, f.fixes)
	}
	delete(all, core.FixUnselectable)
	delete(all, core.FixUntagged) // Not one piece of work.
	names := slices.Sorted(maps.Keys(all))
	fixed := map[core.Fix]bool{}
	total := 0
	var out []step
	for len(out) < steps {
		var best []core.Fix
		bestGain := 0
		consider := func(fixes ...core.Fix) {
			gain := unlocked(functions, union(fixed, set(fixes...))) - total
			if gain*max(1, len(best)) > bestGain*len(fixes) {
				best, bestGain = fixes, gain
			}
		}
		for _, a := range names {
			if !fixed[a] {
				consider(a)
			}
		}
		for i, a := range names {
			for _, b := range names[i+1:] {
				if !fixed[a] && !fixed[b] {
					consider(a, b)
				}
			}
		}
		if bestGain == 0 {
			break
		}
		total += bestGain
		fixed = union(fixed, set(best...))
		out = append(out, step{best, total})
	}
	return out
}

func percent(n, total int) string {
	if total == 0 {
		return "0%"
	}
	return fmt.Sprintf("%.1f%%", 100*float64(n)/float64(total))
}

func render(results []moduleResult, goVersion string) string {
	var functions []blockedFunction
	accepted, unselectable := 0, 0
	for _, r := range results {
		accepted += r.accepted
		for _, f := range r.blocked {
			if f.fixes[core.FixUnselectable] {
				unselectable++
			}
			functions = append(functions, f)
		}
	}
	total := accepted + len(functions)

	appears, alone, afterErrors := map[core.Fix]int{}, map[core.Fix]int{}, map[core.Fix]int{}
	modules := map[core.Fix]map[string]bool{}
	sizes := make([]int, 0, len(functions))
	errorSet := set(errorBundle.fixes...)
	errorTotal := unlocked(functions, errorSet)
	confirmed, hidden, clean := 0, 0, accepted
	for _, f := range functions {
		if f.fixes[core.FixUnselectable] {
			continue
		}
		sizes = append(sizes, len(f.fixes))
		if f.confirmed {
			confirmed++
		}
		if f.hidden {
			hidden++
			clean++
		}
		for fix := range f.fixes {
			appears[fix]++
			if len(f.fixes) == 1 {
				alone[fix]++
				if modules[fix] == nil {
					modules[fix] = map[string]bool{}
				}
				modules[fix][f.module] = true
			}
		}
	}
	for fix := range appears {
		afterErrors[fix] = unlocked(functions, union(errorSet, set(fix))) - errorTotal
	}
	slices.Sort(sizes)

	var b strings.Builder
	line := func(format string, args ...any) { fmt.Fprintf(&b, format+"\n", args...) }
	line("# Real module coverage\n")
	line("<!-- Generated by `go run ./internal/modbench -write`. Do not edit. -->\n")
	line("This page shows how much of ordinary Go code `vergo scan` accepts, and estimates what each compiler improvement would add. It scans %d popular modules, pinned in [modules.yaml](../testdata/modules/modules.yaml), on linux/amd64 with %s and cgo off.\n", len(results), goVersion)
	line("**Scan accepts %d of %d functions (%s).** Half of the rejected functions have at least %d different kinds of blocker, and %d have only one, so few functions are one fix away.\n", accepted, total, percent(accepted, total), median(sizes), count(sizes, 1))

	line("## What each piece of work would unlock\n")
	line("A function counts as unlocked when the work covers every blocker found in it and in the functions it calls in the same module. A caller of one of these functions is counted only if its own blockers are covered too. The last column assumes that errors are supported first.\n")
	line("| Work | Functions unlocked | Modules | Most from one module | On top of errors |")
	line("|---|---:|---:|---:|---:|")
	for _, w := range bundles {
		fixed := set(w.fixes...)
		where := map[string]int{}
		for _, f := range functions {
			if covers(fixed, f.fixes) {
				where[f.module]++
			}
		}
		most := 0
		for _, n := range where {
			most = max(most, n)
		}
		extra := "—"
		if w.name != errorBundle.name {
			extra = fmt.Sprint(unlocked(functions, union(errorSet, fixed)) - errorTotal)
		}
		line("| %s | %d | %d | %d | %s |", w.name, unlocked(functions, fixed), len(where), most, extra)
	}
	line("")

	line("## A good order\n")
	line("Each row adds the fix, or pair of fixes, that unlocks the most functions per fix after the rows above it. Later rows are the least certain, because they add up many estimates.\n")
	line("| Step | Add | New functions | Accepted in total |")
	line("|---:|---|---:|---:|")
	previous := 0
	for i, s := range greedy(functions, 12) {
		names := make([]string, len(s.fixes))
		for j, f := range s.fixes {
			names[j] = fmt.Sprintf("%s (`%s`)", core.FixTitle(f), f)
		}
		line("| %d | %s | %d | %d (%s) |", i+1, strings.Join(names, "; "), s.total-previous, accepted+s.total, percent(accepted+s.total, total))
		previous = s.total
	}
	line("")

	line("## Every blocker\n")
	line("A function appears in each row that blocks it. *Only blocker* counts functions with no other kind of blocker, and *Modules* is where those are.\n")
	line("| Blocker | ID | Functions | Only blocker | Modules | Only blocker besides errors |")
	line("|---|---|---:|---:|---:|---:|")
	fixes := slices.SortedFunc(maps.Keys(appears), func(x, y core.Fix) int {
		return cmp.Or(cmp.Compare(alone[y], alone[x]), cmp.Compare(appears[y], appears[x]), cmp.Compare(x, y))
	})
	for _, fix := range fixes {
		extra := fmt.Sprint(afterErrors[fix])
		if errorSet[fix] {
			extra = "—"
		}
		line("| %s | `%s` | %d | %d | %d | %s |", core.FixTitle(fix), fix, appears[fix], alone[fix], len(modules[fix]), extra)
	}
	line("")

	line("## Modules\n")
	line("| Module | Version | Purpose | Functions | Accepted | |")
	line("|---|---|---|---:|---:|---:|")
	for _, r := range results {
		n := r.accepted + len(r.blocked)
		line("| [%s](https://pkg.go.dev/%s@%s) | %s | %s | %d | %d | %s |", r.Path, r.Path, r.Version, r.Version, r.About, n, r.accepted, percent(r.accepted, n))
	}
	line("")

	line("## How far to trust these numbers\n")
	line("- **Accepted** counts come from the compiler. An accepted function was extracted and rendered. It has no proof.")
	line("- **Untouched receiver fields** are measured. For each of the %d functions blocked by nothing else, the compiler was run with a scalar in place of those fields and accepted the function. That does not settle when skipping a field is sound.", confirmed)
	line("- **Everything else is an estimate and probably high.** The compiler stops at its first blocker, so the rest come from an audit in [blockers.go](../internal/core/blockers.go) that checks each part of a function on its own. Vergo accepts many constructs only in certain combinations, which the audit cannot see. Where the compiler gets as far as the body and the audit finds nothing wrong, the compiler accepts %d of %d functions (%s). Expect no more than that share of the estimates to hold, and less for functions that need several fixes.", clean-hidden, clean, percent(clean-hidden, clean))
	line("- **The sample is hand-picked** and large modules weigh more. Check how many modules a count comes from before relying on it. The gain from function values is mostly generic helpers in one module.")
	line("- %d of the functions are `init` functions or blank declarations, which can never be selected.", unselectable)
	line("")
	line("## Refresh\n")
	line("Run this from the repository root after a change to what Vergo accepts. It downloads the modules and takes about a minute.\n")
	line("```sh\ngo run ./internal/modbench -write\n```\n")
	line("Add `-json DIR` to keep each module's full scan. To see the same list for your own code, run `vergo scan --all-blockers ./...`.")
	return b.String()
}

func median(sorted []int) int {
	if len(sorted) == 0 {
		return 0
	}
	return sorted[len(sorted)/2]
}

func count(values []int, want int) int {
	n := 0
	for _, v := range values {
		if v == want {
			n++
		}
	}
	return n
}
