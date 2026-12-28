package core

import (
	"bytes"
	_ "embed"
	"fmt"
	"go/token"
	"go/types"
	"slices"
	"strings"
	"time"

	"golang.org/x/tools/go/ssa"
)

// The model of a *time.Location is its address, a word that code can only copy and
// compare. Package time compares the location of a Time with nil, &utcLoc and
// &localLoc, so these have fixed addresses. All that Vergo uses is that they differ.
//
// Only rules on 64-bit targets have this model. For other functions, a Time leaves
// out its location, see skipped_fields.go.
const (
	noLocation    = "0"
	utcLocation   = "1"
	localLocation = "2"
)

// locationWord is the type of an address.
const locationWord = "uint64"

func isLocation(t types.Type) bool {
	ptr, ok := types.Unalias(t).(*types.Pointer)
	if !ok {
		return false
	}
	named, ok := types.Unalias(ptr.Elem()).(*types.Named)
	return ok && named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == "time" && named.Obj().Name() == "Location"
}

func (g *graph) location(t types.Type) bool { return g != nil && g.zones && isLocation(t) }

// timeGlobal names the package variable of package time that v is the address of.
func timeGlobal(v ssa.Value) string {
	g, ok := v.(*ssa.Global)
	if !ok || g.Pkg == nil || g.Pkg.Pkg.Path() != "time" {
		return ""
	}
	return g.Name()
}

// locationValue returns the model of v if it is one of the known locations.
func (l *lowering) locationValue(v ssa.Value) *Expr {
	if v == nil || !l.graph.location(v.Type()) {
		return nil
	}
	word := func(s string) *Expr { return &Expr{Op: "const", Type: locationWord, Value: s} }
	switch v := v.(type) {
	case *ssa.Const:
		return word(noLocation)
	case *ssa.Global:
		switch timeGlobal(v) {
		case "utcLoc":
			return word(utcLocation)
		case "localLoc":
			return word(localLocation)
		}
	case *ssa.UnOp:
		if v.Op != token.MUL {
			return nil
		}
		// A program can set time.UTC and time.Local. The report says that Vergo
		// takes them for constants.
		switch name := timeGlobal(v.X); name {
		case "UTC", "Local":
			g := v.X.(*ssa.Global)
			if !l.setOnce(g) {
				return nil
			}
			l.readsConstants(g)
			if name == "UTC" {
				return word(utcLocation)
			}
			return word(localLocation)
		}
	}
	return nil
}

// setOnce reports whether nothing in the package of v changes it after its
// declaration.
func (g *graph) setOnce(v *ssa.Global) bool {
	if once, known := g.errors.setOnce[v]; known {
		return once
	}
	buildPackage(v.Pkg)
	start, stores, others := v.Pkg.Func("init"), 0, 0
	for _, f := range packageFunctions(v.Pkg) {
		for _, b := range f.Blocks {
			for _, inst := range b.Instrs {
				if store, ok := inst.(*ssa.Store); ok && f == start && store.Addr == v {
					stores++
				} else if slices.ContainsFunc(inst.Operands(nil), func(op *ssa.Value) bool { return *op == v }) && !readsVariable(inst, v) {
					others++
				}
			}
		}
	}
	g.errors.setOnce[v] = stores == 1 && others == 0
	return g.errors.setOnce[v]
}

// Vergo reads package time with two small edits. To find the offset of a time zone,
// Go searches the tables of a Location, after it has read those of the computer if
// the location is time.Local. The model has no tables. For nil and &utcLoc, the offset
// is 0. For another location it is an unknown number, a function of the address of
// the location and of the moment. That a zone always gives the same answer is an
// assumption, which reports name.
//
// time.Date searches twice, because it starts from a date and not from a moment. What
// it takes off in the end is also a function of the location and of what it starts with.
//
// If the source of the installed Go release does not have both places, Vergo reads
// it as it is.
var timeEdits = [][2]string{{`
	l := t.loc
	// Avoid function calls when possible.
	if l == nil || l == &localLoc {
		l = l.get()
	}
	sec := t.unixSec()
	if l != &utcLoc {
		if l.cacheZone != nil && l.cacheStart <= sec && sec < l.cacheEnd {
			sec += int64(l.cacheZone.offset)
		} else {
			_, offset, _, _, _ := l.lookup(sec)
			sec += int64(offset)
		}
	}
	return absSeconds(sec + (unixToInternal + internalToAbsolute))
}
`, `
	sec := t.unixSec()
	if t.loc != nil && t.loc != &utcLoc {
		sec += vergoOffset(t.loc, sec)
	}
	return absSeconds(sec + (unixToInternal + internalToAbsolute))
}

func vergoOffset(l *Location, sec int64) int64
func vergoShift(l *Location, sec int64) int64
`}, {`
	_, offset, start, end, _ := loc.lookup(unix)
	if offset != 0 {
		utc := unix - int64(offset)
		// If utc is valid for the time zone we found, then we have the right offset.
		// If not, we get the correct offset by looking up utc in the location.
		if utc < start || utc >= end {
			_, offset, _, _, _ = loc.lookup(utc)
		}
		unix -= int64(offset)
	}
`, `
	if loc != &utcLoc {
		unix -= vergoShift(loc, unix)
	}
`}}

const (
	zoneOffset = "zone-offset"
	zoneShift  = "zone-shift"

	zoneKey        = "time_zones"
	zoneAssumption = "A time zone always gives the same answer for the same moment, and asking it does not panic. This matters only for times that are not in UTC. A proof uses nothing else about the offset of such a zone."
)

//go:embed Zones.lean
var zoneSupport string

var zoneDefinitions = map[string]string{zoneOffset: "Vergo.zoneOffset", zoneShift: "Vergo.zoneShift"}

func asksZone(op string) bool { return zoneDefinitions[op] != "" }

// asksZones reports whether the source of p asks a time zone for its offset.
func (p *Program) asksZones() bool {
	return visitExpressions(p, func(e *Expr) bool { return asksZone(e.Op) })
}

// zoneCall lowers a call of one of the two functions without a body.
func (l *lowering) zoneCall(env bindings, c *ssa.Call) *Expr {
	f := c.Call.StaticCallee()
	if f == nil || f.Pkg == nil || f.Pkg.Pkg.Path() != "time" || len(c.Call.Args) != 2 {
		return nil
	}
	op := map[string]string{"vergoOffset": zoneOffset, "vergoShift": zoneShift}[f.Name()]
	if op == "" {
		return nil
	}
	loc, sec := l.value(env, c.Call.Args[0]), l.value(env, c.Call.Args[1])
	if loc == nil || sec == nil || loc.Type != locationWord || sec.Type != "int64" {
		return nil
	}
	return &Expr{Op: op, Type: "int64", Args: []*Expr{loc, sec}}
}

// answerZone is the evaluator's version. It knows the zone of the computer only.
func answerZone(op string, loc, sec uint64) (uint64, error) {
	if fmt.Sprint(loc) != localLocation {
		return 0, fmt.Errorf("%w: the offset of a time zone", ErrUnknownCall)
	}
	if op == zoneOffset {
		_, offset := time.Unix(int64(sec), 0).Zone()
		return uint64(offset), nil
	}
	t := time.Unix(int64(sec), 0).UTC()
	hour, minute, second := t.Clock()
	return sec - uint64(time.Date(t.Year(), t.Month(), t.Day(), hour, minute, second, 0, time.Local).Unix()), nil
}

// editedTimes returns the edited source of time.go, or src itself. Every line after
// an edit keeps its number.
func editedTimes(src []byte) []byte {
	out := src
	for _, e := range timeEdits {
		if bytes.Count(out, []byte(e[0])) != 1 {
			return src
		}
		lines := strings.Count(e[0], "\n") - strings.Count(e[1], "\n")
		out = bytes.Replace(out, []byte(e[0]), []byte(e[1]+strings.Repeat("\n", lines)), 1)
	}
	return out
}

// LoadTimes loads functions of package time as a rule on a 64-bit target sees them.
func LoadTimes(dir string, names []string) ([]*Program, error) {
	roots, _, err := inspectRoots(dir, "time", names, func(known *errorSources, f *ssa.Function, sizes types.Sizes, args ...types.Type) (p *Program, err error) {
		defer blockCrash(&p, &err)
		g := newGraph(f.Prog, sizes)
		g.errors, g.zones = known.next(), g.bits == 64
		defer g.errors.code.release()
		return g.root(f, args...)
	})
	return roots, err
}
