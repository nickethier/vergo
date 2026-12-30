package core

import (
	"fmt"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"
)

type foldOp uint8

const (
	foldSet   foldOp = iota // to = code
	foldRun                 // code
	foldIf                  // if code { body } else { els }
	foldBlock               // body, which foldLeave can end early
	foldLeave
	foldLoop // a loop without an end, or over the range in code
	foldBreak
)

// foldNode is a statement of the result.
type foldNode struct {
	op        foldOp
	code      foldCode
	to        []string // the variables that it sets, or those of a range
	types     []types.Type
	pure      bool     // Nothing is lost without it if no code reads what it sets.
	ends      bool     // The code ends here.
	stop      foldCode // for the branch that ends a loop: its condition
	body, els []*foldNode
	label     string
	define    bool
}

// foldCode is Go code. A bit is text, the name of a variable, or the body of a
// function literal.
type foldCode []foldBit

type foldBit struct {
	s       string
	v       string
	nodes   []*foldNode
	literal bool
}

// foldedFunction writes the rule with the given body. It also returns the number
// of statements.
func (h *handed) foldedFunction(root *types.Func, body []*foldNode, aliased map[string]bool) (string, int) {
	c := &foldCleaner{aliased: aliased}
	for v := range root.Signature().Params().Variables() {
		if v.Name() != "" && v.Name() != "_" {
			c.params = append(c.params, paramName(v))
		}
	}
	for range 40 {
		body = c.clean(body)
		if !c.changed {
			break
		}
	}
	c.count(body)
	body = c.declare(body, h)
	p := &foldPrinter{names: h}
	p.line("func %s(", root.Name())
	for v := range root.Signature().Params().Variables() {
		name := "_"
		if v.Name() != "" && v.Name() != "_" {
			name = paramName(v)
		}
		p.line("%s %s,", name, h.typeName(v.Type()))
	}
	p.line(") (")
	for v := range root.Signature().Results().Variables() {
		p.line("%s,", h.typeName(v.Type()))
	}
	p.line(") {")
	p.list(body)
	if len(body) == 0 || !body[len(body)-1].ends {
		p.line(`panic("vergo")`)
	}
	p.line("}")
	return p.out.String(), p.size
}

type foldPrinter struct {
	names *handed
	out   strings.Builder
	size  int
}

func (p *foldPrinter) line(format string, args ...any) { fmt.Fprintf(&p.out, format+"\n", args...) }

func (p *foldPrinter) code(c foldCode) string {
	var out strings.Builder
	for _, b := range c {
		out.WriteString(b.s)
		out.WriteString(b.v)
		if b.literal {
			inner := &foldPrinter{names: p.names}
			inner.line("{")
			inner.list(b.nodes)
			if len(b.nodes) == 0 || !b.nodes[len(b.nodes)-1].ends {
				inner.line(`panic("vergo")`)
			}
			out.WriteString(inner.out.String() + "}")
			p.size += inner.size
		}
	}
	return out.String()
}

func (p *foldPrinter) list(list []*foldNode) {
	for _, n := range list {
		p.size++
		switch n.op {
		case foldSet:
			op := "="
			if n.define {
				op = ":="
			}
			code := p.code(n.code)
			if one, ok := strings.CutPrefix(code, "("+n.to[0]+" + "); ok && !n.define && token.IsIdentifier(strings.TrimSuffix(one, "(1))")) {
				p.line("%s++", n.to[0])
				continue
			}
			p.line("%s %s %s", strings.Join(n.to, ", "), op, code)
		case foldRun:
			p.line("%s", p.code(n.code))
		case foldIf:
			p.line("if %s {", p.code(n.code))
			p.list(n.body)
			if len(n.els) != 0 {
				p.line("} else {")
				p.list(n.els)
			}
			p.line("}")
		case foldBlock:
			p.line("%s: switch { default:", n.label)
			p.list(n.body)
			p.line("}")
		case foldLeave:
			p.line("break %s", n.label)
		case foldBreak:
			p.line("break %s", n.label)
		case foldLoop:
			body, head := n.body, ""
			switch {
			case n.code != nil && len(n.to) != 0:
				head = strings.Join(n.to, ", ") + " := " + p.code(n.code)
			case n.code != nil:
				head = p.code(n.code)
			case len(body) != 0 && body[0].stop != nil && len(body[0].els) == 0:
				head, body = p.code(body[0].stop), body[1:]
			}
			if jumpsTo(body, foldBreak, n.label) {
				p.line("%s:", n.label)
			}
			p.line("for %s {", head)
			p.list(body)
			p.line("}")
		}
	}
}

func jumpsTo(list []*foldNode, op foldOp, label string) bool {
	return slices.ContainsFunc(list, func(n *foldNode) bool {
		return n.op == op && n.label == label || jumpsTo(n.body, op, label) || jumpsTo(n.els, op, label)
	})
}

// foldCleaner makes the code look like code that a person writes, because other
// parts of Vergo look for such code.
type foldCleaner struct {
	params  []string
	changed bool
	reads   map[string]int
	writes  map[string]int
	aliased map[string]bool // variables that code changes in place
}

func (c *foldCleaner) clean(list []*foldNode) []*foldNode {
	c.changed = false
	list = c.tidy(list)
	c.count(list)
	list = c.shorten(list)
	c.count(list)
	return c.forward(list)
}

// tidy drops labels that nothing needs and branches that do nothing.
func (c *foldCleaner) tidy(list []*foldNode) []*foldNode {
	var out []*foldNode
	for _, n := range list {
		for i := range n.code {
			if n.code[i].literal {
				n.code[i].nodes = c.tidy(n.code[i].nodes)
			}
		}
		n.body, n.els = c.tidy(n.body), c.tidy(n.els)
		switch n.op {
		case foldIf:
			if len(n.body) == 0 && len(n.els) == 0 {
				c.changed = true
				continue
			}
			if len(n.body) == 0 {
				n.code, n.body, n.els = negated(n.code), n.els, nil
				c.changed = true
			}
			n.ends = len(n.body) != 0 && len(n.els) != 0 && n.body[len(n.body)-1].ends && n.els[len(n.els)-1].ends
			if x := oneChoice(n); x != nil {
				n, c.changed = x, true
			}
		case foldBlock:
			n.body = c.dropLast(c.nest(n.body, n.label), n.label)
			if n.label == "" || !jumpsTo(n.body, foldLeave, n.label) {
				out = append(out, n.body...)
				c.changed = true
				continue
			}
		}
		out = append(out, n)
	}
	return out
}

// oneChoice turns
//
//	if a { x = b } else { x = false }
//
// and the like into x = (a && b), or returns nil.
func oneChoice(n *foldNode) *foldNode {
	if n.stop != nil || len(n.body) != 1 || len(n.els) != 1 {
		return nil
	}
	yes, no := n.body[0], n.els[0]
	if yes.op != foldSet || no.op != foldSet || !yes.pure || !no.pure || len(yes.to) != 1 || len(no.to) != 1 || yes.to[0] != no.to[0] || yes.to[0] == "_" || !types.Identical(yes.types[0], types.Typ[types.Bool]) {
		return nil
	}
	out := *yes
	switch {
	case isTruth(yes.code, true) && isTruth(no.code, false):
		out.code = n.code
	case isTruth(no.code, false):
		out.code = joined("(", n.code, " && ", yes.code, ")")
	case isTruth(yes.code, true):
		out.code = joined("(", n.code, " || ", no.code, ")")
	default:
		return nil
	}
	return &out
}

func isTruth(code foldCode, b bool) bool {
	return len(code) == 1 && (code[0].s == fmt.Sprint(b) || code[0].s == fmt.Sprintf("bool(%t)", b))
}

// negated is !code.
func negated(code foldCode) foldCode {
	if len(code) > 2 && code[0].s == "(!" && code[len(code)-1].s == ")" {
		return code[1 : len(code)-1]
	}
	return joined("(!", code, ")")
}

// nest puts the rest of a block into the other way of a branch that leaves it:
//
//	if a { ...; break done }          if a { ... } else { rest }
//	rest
func (c *foldCleaner) nest(list []*foldNode, label string) []*foldNode {
	for i, n := range list {
		if n.op != foldIf || n.stop != nil || i == len(list)-1 {
			continue
		}
		rest := list[i+1:]
		switch leaves := func(l []*foldNode) bool {
			return len(l) != 0 && l[len(l)-1].op == foldLeave && l[len(l)-1].label == label
		}; {
		case leaves(n.body):
			n.els = append(slices.Clip(n.els), rest...)
		case leaves(n.els):
			n.body = append(slices.Clip(n.body), rest...)
		default:
			continue
		}
		c.changed = true
		n.body, n.els = c.nest(n.body, label), c.nest(n.els, label)
		return list[:i+1]
	}
	return list
}

// dropLast drops jumps to the end of a block from its last statement.
func (c *foldCleaner) dropLast(list []*foldNode, label string) []*foldNode {
	if len(list) == 0 {
		return list
	}
	switch last := list[len(list)-1]; {
	case last.op == foldLeave && last.label == label:
		c.changed = true
		return list[:len(list)-1]
	case last.op == foldIf:
		last.body, last.els = c.dropLast(last.body, label), c.dropLast(last.els, label)
		last.ends = false
	case last.op == foldBlock:
		last.body = c.dropLast(last.body, label)
	}
	return list
}

func (c *foldCleaner) count(list []*foldNode) {
	c.reads, c.writes = map[string]int{}, map[string]int{}
	for _, p := range c.params {
		c.writes[p]++
	}
	countNames(list, c.reads, c.writes)
}

func countNames(list []*foldNode, reads, writes map[string]int) {
	for _, n := range list {
		countCode(n.code, reads, writes)
		for _, name := range n.to {
			if name == "_" {
				continue
			}
			writes[name]++
		}
		countNames(n.body, reads, writes)
		countNames(n.els, reads, writes)
	}
}

func countCode(code foldCode, reads, writes map[string]int) {
	for _, b := range code {
		if b.v != "" {
			reads[b.v]++
		}
		countNames(b.nodes, reads, writes)
	}
}

// shorten drops what nothing reads, and variables that only have the value of
// another one or a constant.
func (c *foldCleaner) shorten(list []*foldNode) []*foldNode {
	var out []*foldNode
	for i := 0; i < len(list); i++ {
		n := list[i]
		for j := range n.code {
			if n.code[j].literal {
				n.code[j].nodes = c.shorten(n.code[j].nodes)
			}
		}
		if n.op == foldSet {
			used := false
			for j, name := range n.to {
				if name != "_" && c.reads[name] == 0 {
					n.to[j] = "_"
					c.changed = true
				}
				used = used || n.to[j] != "_"
			}
			if !used && n.pure {
				c.changed = true
				continue
			}
			if name := n.to[0]; used && len(n.to) == 1 && c.writes[name] == 1 && !c.aliased[name] && c.replaceable(n.code) && !(floatType(n.types[0]) && constantCode(n.code)) {
				after := map[string]int{}
				rest := list[i+1:]
				countNames(rest, after, map[string]int{})
				if after[name] == c.reads[name] {
					putInstead(rest, name, n.code)
					c.changed = true
					for _, b := range n.code {
						if b.v != "" {
							c.reads[b.v] += after[name] - 1
						}
					}
					c.reads[name] = 0
					continue
				}
			}
		}
		n.body, n.els = c.shorten(n.body), c.shorten(n.els)
		out = append(out, n)
	}
	return out
}

// replaceable reports whether code is a constant or a variable that never changes.
func (c *foldCleaner) replaceable(code foldCode) bool {
	if len(code) == 1 && code[0].v != "" {
		return c.writes[code[0].v] == 1 && !c.aliased[code[0].v]
	}
	return constantCode(code)
}

// constantCode reports whether code is true, false or type(value), where the value
// can be nil.
func constantCode(code foldCode) bool {
	return len(code) == 1 && code[0].nodes == nil && strings.HasSuffix(code[0].s, ")") && !strings.HasPrefix(code[0].s, "make(") || len(code) == 1 && (code[0].s == "true" || code[0].s == "false")
}

// forward puts what a variable holds in its place until one of them changes, and
// drops values that the next assignment replaces.
func (c *foldCleaner) forward(list []*foldNode) []*foldNode {
	var out []*foldNode
	for i, n := range list {
		for j := range n.code {
			if n.code[j].literal {
				n.code[j].nodes = c.forward(n.code[j].nodes)
			}
		}
		n.body, n.els = c.forward(n.body), c.forward(n.els)
		if n.op != foldSet || len(n.to) != 1 || n.to[0] == "_" || c.aliased[n.to[0]] {
			out = append(out, n)
			continue
		}
		name, rest := n.to[0], list[i+1:]
		if n.pure && overwritten(rest, name) {
			c.changed = true
			continue
		}
		// Go computes floats without a variable as constants, see noZero.
		pure := n.pure && (!floatType(n.types[0]) || slices.ContainsFunc(n.code, func(b foldBit) bool { return b.v != "" }))
		if pure && len(rest) != 0 && rest[0].op == foldRun && rest[0].ends {
			rest[0].code, c.changed = putInsteadCode(rest[0].code, name, n.code), true
			continue // Nothing runs after a return.
		}
		reads := map[string]int{}
		countCode(n.code, reads, reads)
		copied := pure && constantCode(n.code) || len(n.code) == 1 && n.code[0].v != "" && !c.aliased[n.code[0].v]
		if copied && reads[name] == 0 {
			for _, m := range rest {
				inside, writes := map[string]int{}, map[string]int{}
				countNames([]*foldNode{m}, inside, writes)
				changes := writes[name] != 0
				for v := range reads {
					changes = changes || writes[v] != 0
				}
				if changes {
					if m.op == foldSet && inside[name] != 0 {
						m.code, c.changed = putInsteadCode(m.code, name, n.code), true
					}
					break
				}
				if inside[name] != 0 {
					putInstead([]*foldNode{m}, name, n.code)
					c.changed = true
				}
			}
		} else if pure && c.reads[name] == 1 && c.writes[name] == 1 && len(rest) != 0 && (rest[0].op == foldSet || rest[0].op == foldRun || rest[0].op == foldIf && rest[0].stop == nil) && slices.ContainsFunc(rest[0].code, func(b foldBit) bool { return b.v == name }) && !slices.ContainsFunc(n.code, func(b foldBit) bool { return b.literal }) {
			rest[0].code, c.changed = putInsteadCode(rest[0].code, name, n.code), true
			continue
		}
		out = append(out, n)
	}
	return out
}

// overwritten reports whether the code sets name again before it reads it.
func overwritten(list []*foldNode, name string) bool {
	for _, n := range list {
		reads := map[string]int{}
		countCode(n.code, reads, reads)
		if reads[name] != 0 {
			return false
		}
		if n.op == foldIf && n.stop == nil && overwritten(n.body, name) && overwritten(n.els, name) {
			return true
		}
		if n.op != foldSet && n.op != foldRun || n.ends {
			return false
		}
		if slices.Contains(n.to, name) {
			return true
		}
	}
	return false
}

func putInstead(list []*foldNode, name string, by foldCode) {
	for _, n := range list {
		n.code, n.stop = putInsteadCode(n.code, name, by), putInsteadCode(n.stop, name, by)
		putInstead(n.body, name, by)
		putInstead(n.els, name, by)
	}
}

func putInsteadCode(code foldCode, name string, by foldCode) foldCode {
	var out foldCode
	for _, b := range code {
		if b.v == name {
			out = append(out, by...)
			continue
		}
		putInstead(b.nodes, name, by)
		out = append(out, b)
	}
	return out
}

// declare puts the declaration of each variable where the code first needs it.
func (c *foldCleaner) declare(list []*foldNode, h *handed) []*foldNode {
	total := map[string]int{}
	kinds := map[string]types.Type{}
	countUses(list, total)
	typesOf(list, kinds)
	done := map[string]bool{}
	for _, name := range c.params {
		done[name] = true
	}
	return c.declareIn(list, total, kinds, done, h)
}

// setInLoop reports whether a loop in list sets name.
func setInLoop(list []*foldNode, name string, loop bool) bool {
	return slices.ContainsFunc(list, func(n *foldNode) bool {
		inside := loop || n.op == foldLoop
		return loop && n.op == foldSet && slices.Contains(n.to, name) || setInLoop(n.body, name, inside) || setInLoop(n.els, name, inside)
	})
}

func countUses(list []*foldNode, uses map[string]int) { countNames(list, uses, uses) }

func typesOf(list []*foldNode, kinds map[string]types.Type) {
	for _, n := range list {
		if n.op == foldSet {
			for i, name := range n.to {
				kinds[name] = n.types[i]
			}
		}
		for _, b := range n.code {
			typesOf(b.nodes, kinds)
		}
		typesOf(n.body, kinds)
		typesOf(n.els, kinds)
	}
}

func (c *foldCleaner) declareIn(list []*foldNode, total map[string]int, kinds map[string]types.Type, done map[string]bool, h *handed) []*foldNode {
	uses := make([]map[string]int, len(list))
	here := map[string]int{}
	for i, n := range list {
		uses[i] = map[string]int{}
		countUses([]*foldNode{n}, uses[i])
		for name, k := range uses[i] {
			here[name] += k
		}
	}
	// inner reports whether one list inside n has all uses.
	inner := func(n *foldNode, name string) bool {
		lists := [][]*foldNode{n.body, n.els}
		for _, b := range n.code {
			lists = append(lists, b.nodes)
		}
		return slices.ContainsFunc(lists, func(l []*foldNode) bool {
			m := map[string]int{}
			countUses(l, m)
			return m[name] == total[name]
		})
	}
	var out []*foldNode
	for i, n := range list {
		var first []string
		for _, name := range slices.Sorted(maps.Keys(uses[i])) {
			if !done[name] && kinds[name] != nil && here[name] == total[name] && !inner(n, name) {
				if c.aliased[name] && !slices.Contains(n.to, name) && setInLoop([]*foldNode{n}, name, false) {
					panic(foldError{token.NoPos, "a variable that each pass of a loop makes, and that code after the loop uses"})
				}
				first = append(first, name)
				done[name] = true
			}
		}
		reads := map[string]int{}
		countCode(n.code, reads, reads)
		if n.op == foldSet && len(first) != 0 && !slices.ContainsFunc(n.to, func(name string) bool { return name != "_" && !slices.Contains(first, name) }) && !slices.ContainsFunc(n.to, func(name string) bool { return reads[name] != 0 }) {
			n.define = true
			first = slices.DeleteFunc(first, func(name string) bool { return slices.Contains(n.to, name) })
		}
		for _, name := range first {
			out = append(out, &foldNode{op: foldRun, code: codeOf("var " + name + " " + h.typeName(kinds[name]))})
		}
		n.body = c.declareIn(n.body, total, kinds, done, h)
		n.els = c.declareIn(n.els, total, kinds, done, h)
		for j := range n.code {
			if n.code[j].literal {
				n.code[j].nodes = c.declareIn(n.code[j].nodes, total, kinds, done, h)
			}
		}
		out = append(out, n)
	}
	return out
}
