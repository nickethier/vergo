package core

import (
	"encoding/hex"
	"fmt"
	"slices"
	"strconv"
	"strings"
)

// Obligation describes a static proof site, not an elaborated Lean goal or
// a claim that any particular tactic has discharged it. Hypotheses use
// zero-based IR argument and slot names. Step paths assume the invariant
// being established, not the conditions of an arbitrary entry path.
type Obligation struct {
	ID         string   `json:"id"`
	Kind       string   `json:"kind"`
	Package    string   `json:"package"`
	Function   string   `json:"function"`
	Location   Location `json:"location"`
	Hypotheses []string `json:"hypotheses"`
	Goal       string   `json:"goal"`
}

// Obligations returns deterministic, program-relative IDs. A path records
// callee indices, entry or step, branch directions and local check index.
// Whitespace, identifier spelling and physical positions are not part of
// the ID. Evidence must still bind each inventory to the current IR digest.
func Obligations(p *Program) []Obligation {
	if Validate(p) != nil {
		return nil
	}
	var out []Obligation
	collectSites(p, "", &out)
	return out
}

func collectSites(p *Program, prefix string, out *[]Obligation) {
	var walk func(*Node, string, []string, bool)
	walk = func(n *Node, path string, hypotheses []string, step bool) {
		add := func(kind, suffix string, loc Location, goal string) {
			*out = append(*out, Obligation{
				ID: prefix + path + "." + kind + suffix, Kind: kind, Package: p.Package, Function: p.Function,
				Location: loc, Hypotheses: slices.Clone(hypotheses), Goal: goal,
			})
		}
		for i, e := range n.Checks {
			loc := p.locations.checks[e]
			idx := fmt.Sprintf(".%d", i)
			switch operationCheck(e) {
			case checkAlloc:
				add("allocation", idx, loc, fmt.Sprintf("0 <= %s && %s <= %s && %s < 2^%d", p.describe(e.Args[0]), p.describe(e.Args[0]), p.describe(e.Args[1]), p.describe(e.Args[1]), p.Bits-1))
			case checkWindow:
				x, lo, hi, m := p.describe(e.Args[0]), p.describe(e.Args[1]), p.describe(e.Args[2]), p.describe(e.Args[3])
				add("bounds", idx, loc, fmt.Sprintf("0 <= %s && %s <= %s && %s <= %s && %s <= cap(%s)", lo, lo, hi, hi, m, m, x))
			case checkHead:
				add("bounds", idx, loc, "0 < len("+p.describe(e.Args[0])+")")
			case checkExtend:
				add("capacity", idx, loc, fmt.Sprintf("len(%s) + len(%s) < 2^%d", p.describe(e.Args[0]), p.describe(e.Args[1]), p.Bits-1))
			case checkSubstring:
				lo, hi := p.describe(e.Args[1]), p.describe(e.Args[2])
				limit := "len(" + p.describe(e.Args[0]) + ")"
				goal := lo + " <= " + hi
				if lo != "0" {
					goal = "0 <= " + goal
				}
				if hi != limit {
					goal += " && " + hi + " <= " + limit
				}
				add("bounds", idx, loc, goal)
			case checkRead:
				x, j := p.describe(e.Args[0]), p.describe(e.Args[1])
				add("bounds", idx, loc, fmt.Sprintf("0 <= %s && %s < len(%s)", j, j, x))
			case checkWrite:
				x, j := p.describe(e.Args[0]), p.describe(e.Args[1])
				add("write_bounds", idx, loc, fmt.Sprintf("0 <= %s && %s < len(%s)", j, j, x))
			case checkCall:
				add("call_precondition", idx, loc, "Establish the callee preconditions for "+p.describe(e))
			case checkInt:
				add("arithmetic", idx, loc, fmt.Sprintf("Justify %s at int%d width, accounting for any wraparound", p.describe(e), p.Bits))
			case checkDivisor:
				add("arithmetic", idx, loc, "Show "+p.describe(e.Args[1])+" != 0 or prove the contract's divide-by-zero outcome")
			case checkTruncate:
				add("arithmetic", idx, loc, "Show that "+e.Type+" can hold "+p.describe(e.Args[0])+" without its fraction")
			case checkShift:
				add("arithmetic", idx, loc, "Show 0 <= "+p.describe(e.Args[1])+" or prove the contract's negative-shift panic outcome")
			}
		}
		loc := p.locations.exits[n]
		switch n.Kind {
		case "branch":
			cond := p.describe(n.Cond)
			walk(n.Yes, path+".yes", append(hypotheses, cond), step)
			walk(n.No, path+".no", append(hypotheses, "!("+cond+")"), step)
		case "jump":
			add("edge", "", loc, fmt.Sprintf("Establish block %d with simultaneous arguments (%s)", n.Target, p.arguments(n.Values)))
		case "next":
			state := "(" + p.arguments(n.Values) + ")"
			if step {
				add("invariant", "", loc, "Preserve the invariant after simultaneous slot update to "+state)
				if p.genericLoop() {
					add("progress", "", loc, "For termination, show the remaining measure decreases on the transition to "+state)
				} else {
					add("progress", "", loc, "Show the remaining measure decreases for "+state+" and the next visit fits the fuel budget")
				}
			} else {
				add("invariant", "", loc, "Establish the loop invariant at initial slots "+state)
			}
			if p.genericLoop() {
				add("budget", "", loc, "For a completed result, cover the remaining header visits from "+state+", including the final exit check")
			}
		case "return":
			if p.Writable {
				add("frame", "", loc, "Show that the result has the original length and preserves every element outside the contract’s writable interval")
			}
			add("postcondition", "", loc, "Establish the contract for return ("+p.arguments(n.Values)+")")
		case "propagate":
			add("postcondition", "", loc, "Preserve the callee fault and project its completed writes into caller order")
		case "nilFault":
			add("postcondition", "", loc, "Show that the nil dereference preserves the preceding writes ("+p.arguments(n.Values)+")")
		case "panic":
			add("postcondition", "", loc, "Show this panic satisfies the contract or the path is unreachable")
		}
	}
	var inputs []string
	for i, t := range p.Inputs {
		inputs = append(inputs, fmt.Sprintf("arg%d : %s", i, t))
	}
	walk(p.Entry, "entry", inputs, false)
	for i, b := range p.Blocks {
		hs := slices.Clone(inputs)
		for j, t := range b.Params {
			hs = append(hs, fmt.Sprintf("param%d : %s", j, t))
		}
		walk(b.Body, fmt.Sprintf("block.%d", i+1), hs, p.Step != nil)
	}
	if p.Step != nil {
		for i, t := range p.Slots {
			inputs = append(inputs, fmt.Sprintf("slot%d : %s", i, t))
		}
		walk(p.Step, "step", append(inputs, "loop invariant holds at current slots"), true)
	}
	for i, q := range p.Callees {
		collectSites(q, fmt.Sprintf("%scallee.%d.", prefix, i), out)
	}
}

func (p *Program) arguments(es []*Expr) string {
	args := make([]string, len(es))
	for i, e := range es {
		args[i] = p.describe(e)
	}
	return strings.Join(args, ", ")
}

func (p *Program) describe(e *Expr) string {
	switch e.Op {
	case "alloc", "window", "copyAt", "refresh", "copied", "observe", "clearSpare", "extend", "cap", "head":
		return e.Op + "(" + p.arguments(e.Args) + ")"
	case "arg", "slot", "param":
		return fmt.Sprintf("%s%d", e.Op, e.ID)
	case "zero-array":
		return e.Type + "{}"
	case "const":
		if e.Type == "string" {
			raw, _ := hex.DecodeString(e.Value)
			return strconv.Quote(string(raw))
		}
		if float(e.Type) {
			return floatText(e)
		}
		return e.Value
	case "call":
		q := p.callee(e.ID)
		return q.Package + "." + q.Function + "(" + p.arguments(e.Args) + ")"
	case "convert", "truncate", "struct", "byte-copy":
		return e.Type + "(" + p.arguments(e.Args) + ")"
	case "field":
		return p.describe(e.Args[0]) + "." + p.fields(e.Args[0].Type)[e.ID].Name
	case "extract":
		return fmt.Sprintf("%s.%s%d", p.describe(e.Args[0]), e.Op, e.ID)
	case "read":
		return p.describe(e.Args[0]) + "[" + p.describe(e.Args[1]) + "]"
	case "float-negate":
		return "-(" + p.describe(e.Args[0]) + ")"
	case "complement":
		return "^(" + p.describe(e.Args[0]) + ")"
	case "substring":
		return p.describe(e.Args[0]) + "[" + p.describe(e.Args[1]) + ":" + p.describe(e.Args[2]) + "]"
	case answerOp, timePartOp:
		return "result " + strconv.Itoa(e.ID+1) + " of " + e.Value
	case "make", "list", sortedList, "append", "concat", "next-offset", "decode-rune", "store", "put", "len", "min", "max", "!", "byte-table", "lookup", "map-get", "map-has", "map-entry", "map-delete", "map-key", mapUnion, mapList, mapValues, "index-byte", "count-byte", textSearch, zoneOffset, zoneShift, digestOp, arrayBytes, decimalText, paddedText, worldOp, steadyOp, "float-bits", "float-add", "float-sub", "float-mul", "float-div", "float-min", "float-max", "float-floor", "float-ceil", "float-trunc", "float-round":
		return e.Op + "(" + p.arguments(e.Args) + ")"
	default:
		return "(" + p.describe(e.Args[0]) + " " + e.Op + " " + p.describe(e.Args[1]) + ")"
	}
}

// MachineObligations binds each proof site to its independently lowered root.
func MachineObligations(roots []*Program) []Obligation {
	var out []Obligation
	for _, p := range roots {
		sites := Obligations(p)
		for i := range sites {
			sites[i].ID = p.Function + "." + sites[i].ID
		}
		out = append(out, Obligation{
			ID: p.Function + ".preserve", Kind: "preservation",
			Package: p.Package, Function: p.Function, Location: p.locations.function,
			Hypotheses: []string{"I(receiver)"},
			Goal:       "Prove I(next state) for every payload of " + p.Function + ", including rejection paths",
		})
		out = append(out, sites...)
	}
	return out
}
