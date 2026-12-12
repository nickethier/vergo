package core

import "strings"

func (v *view) leaf(x string) string {
	if v.quote {
		return "(.yield " + x + ")"
	}
	return x
}
func (v *view) branch(test, a, b string) string {
	if v.quote {
		return "(.branch (" + test + ") " + a + " " + b + ")"
	}
	return "(if " + test + " then " + a + " else " + b + ")"
}

func (v *view) result(n *Node) string {
	values := []string{}
	for _, e := range n.Values {
		values = append(values, v.term(e))
	}
	if n.Kind == "next" {
		if v.mode == "scan" && len(values) == 1 {
			values = append(values, "0")
		}
		return par(".next " + strings.Join(values, " "))
	}
	if n.Kind == "panic" {
		if v.mode != "scan" && v.mode != "signed" {
			v.reject("panic outcome unavailable")
		}
		return ".panic"
	}
	x := values[0]
	switch v.mode {
	case "scalar":
		if v.p.Results[0] == "bool" {
			return par(".flag " + x)
		}
		return par(".number " + x)
	case "add64", "values":
		return tuple(values)
	case "scan", "signed":
		if v.p.Results[0] == "bool" {
			if n.Values[0].Op == "const" {
				if x == "true" {
					x = "1"
				} else {
					x = "0"
				}
			} else {
				x = par("if " + v.relation(n.Values[0]) + " then 1 else 0")
			}
		} else if v.mode == "scan" && n.Values[0].Op != "const" {
			x = par("Int.ofNat " + x)
		}
		return par(".done " + x)
	case "mid":
		return par("some " + x)
	case "lower-bound", "binary", "byte-loop":
		return par(".done " + strings.Join(values, " "))
	}
	return x
}

func (v *view) node(n *Node) string {
	var r string
	if n.Kind == "branch" {
		cond := v.relation(n.Cond)
		yes, no := v.node(n.Yes), v.node(n.No)
		r = v.branch(cond, yes, no)
	} else {
		r = v.leaf(v.result(n))
	}
	var guards []string
	var binding string
	for _, e := range n.Checks {
		switch e.Op {
		case "call":
			ns := v.callee[e.ID]
			if ns == "Child" || ns == "Mid" {
				if binding != "" {
					v.reject("multiple partial calls in one block")
				}
				if ns == "Child" {
					binding = "Child.implementation " + v.term(e.Args[0]) + " [] " + v.term(e.Args[1])
				} else {
					binding = "Mid.implementation " + v.term(e.Args[0]) + " " + v.term(e.Args[1])
				}
			}
		case "read":
			i, x := v.term(e.Args[1]), v.term(e.Args[0])
			if v.mode == "signed" {
				guards = append(guards, "0 ≤ "+i+" ∧ "+i+" < ("+x+".length : Int)")
			} else {
				guards = append(guards, i+" < "+x+".length")
			}
		case "+":
			if v.mid != nil {
				if s, _, ok := wordSum(v.mid); ok && s == e {
					continue
				}
			}
			if v.mode == "signed" && (e.Args[1].Op != "const" || strings.HasPrefix(e.Args[1].Value, "-")) {
				v.reject("signed increment requires a nonnegative constant")
			}
			g := v.term(e) + " < indexLimit"
			if v.mode == "scan" {
				guards = append([]string{g}, guards...)
			} else {
				guards = append(guards, g)
			}
		case "-":
			if v.mode == "signed" {
				// len(xs)-1 is always representable. An arbitrary signed
				// loop slot may already be at the minimum machine int.
				if e.Args[0].Op != "len" {
					guards = append(guards, "-indexLimit ≤ "+v.term(e))
				}
			} else {
				guards = append(guards, v.term(e.Args[1])+" ≤ "+v.term(e.Args[0]))
			}
		case "/", "%":
			if e.Args[1].Op == "const" && e.Args[1].Value != "0" {
				continue
			}
			y := v.term(e.Args[1])
			if v.mode == "values" {
				v.reject("potential division by zero in a total value function")
			} else if v.mode == "scalar" {
				r = v.branch(y+" = 0", v.leaf(".divideByZero"), r)
			} else {
				guards = append(guards, y+" ≠ 0")
			}
		default:
			v.reject("unsupported deferred operation " + e.Op)
		}
	}
	failure := ".invalid"
	if v.mode == "mid" {
		failure = "none"
	}
	if v.mode == "signed" {
		for i := len(guards) - 1; i >= 0; i-- {
			r = v.branch(guards[i], r, v.leaf(failure))
		}
	} else if len(guards) > 0 {
		r = v.branch(strings.Join(guards, " ∧ "), r, v.leaf(failure))
	}
	if binding != "" {
		if !v.quote {
			v.binding = binding
		}
		if strings.HasPrefix(binding, "Mid.") {
			r = "(match " + binding + " with | none => " + v.leaf(".invalid") + " | some bound => " + r + ")"
		} else {
			r = "(match " + binding + " with | .done bound => " + r + " | .panic => " + v.leaf(".panic") + " | .exhausted => " + v.leaf(".exhausted") + " | _ => " + v.leaf(".invalid") + ")"
		}
	}
	return r
}
