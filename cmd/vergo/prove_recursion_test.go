package main

import (
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/check"
)

// Models of functions that call themselves, and of loops over linked lists,
// written by hand in the shape that the compiler gives them. FUN(i, args; x => e)
// calls function number i of a rule, and SELF(args; x => e) is a self call.
type handModel struct {
	// name is the Go function, params its Lean binders and types their types.
	name, params, types, result string
	// body is the function, or one pass of its loop if state is set.
	body string
	// state has the types of the loop variables, and entry their first values.
	state, entry string
}

const handSupport = `namespace Vergo
inductive Run (α : Type) where
  | done (value : α)
  | panic
  | exhausted
  deriving DecidableEq, Repr

def Run.bind (result : Run α) (next : α → β) (panic exhausted : β) : β :=
  match result with
  | .done x => next x
  | .panic => panic
  | .exhausted => exhausted
end Vergo

`

// handTypes are type Node struct { Val int; Next *Node } and
// type Tree struct { Left, Right *Tree; V int }.
const handTypes = `inductive GoRecords.«NodePointer» where
  | null
  | node («f_Val» : Int) («f_Next» : GoRecords.«NodePointer»)
  deriving DecidableEq, Repr
structure GoRecords.«Node» where
  «f_Val» : Int
  «f_Next» : GoRecords.«NodePointer»
  deriving DecidableEq, Repr
def GoRecords.«NodePointer».«f_NonNil» : GoRecords.«NodePointer» → Bool
  | .null => false
  | .node .. => true
def GoRecords.«NodePointer».«f_Value» : GoRecords.«NodePointer» → GoRecords.«Node»
  | .null => ⟨0, .null⟩
  | .node a b => ⟨a, b⟩
def GoRecords.«NodePointer».«of» (value : GoRecords.«Node») : GoRecords.«NodePointer» := .node value.«f_Val» value.«f_Next»
def GoRecords.«NodePointer».«nodes» : GoRecords.«NodePointer» → Nat
  | .null => 0
  | .node _ b => 1 + b.«nodes»
def GoRecords.«NodePointer».«Valid» : GoRecords.«NodePointer» → Prop
  | .null => True
  | .node a b => (-9223372036854775808 ≤ a ∧ a ≤ 9223372036854775807) ∧ b.«Valid»

inductive GoRecords.«TreePointer» where
  | null
  | node («f_Left» : GoRecords.«TreePointer») («f_Right» : GoRecords.«TreePointer») («f_V» : Int)
  deriving DecidableEq, Repr
structure GoRecords.«Tree» where
  «f_Left» : GoRecords.«TreePointer»
  «f_Right» : GoRecords.«TreePointer»
  «f_V» : Int
  deriving DecidableEq, Repr
def GoRecords.«TreePointer».«f_NonNil» : GoRecords.«TreePointer» → Bool
  | .null => false
  | .node .. => true
def GoRecords.«TreePointer».«f_Value» : GoRecords.«TreePointer» → GoRecords.«Tree»
  | .null => ⟨.null, .null, 0⟩
  | .node a b c => ⟨a, b, c⟩
def GoRecords.«TreePointer».«of» (value : GoRecords.«Tree») : GoRecords.«TreePointer» := .node value.«f_Left» value.«f_Right» value.«f_V»
def GoRecords.«TreePointer».«nodes» : GoRecords.«TreePointer» → Nat
  | .null => 0
  | .node a b _ => 1 + a.«nodes» + b.«nodes»
def GoRecords.«TreePointer».«Valid» : GoRecords.«TreePointer» → Prop
  | .null => True
  | .node a b c => a.«Valid» ∧ b.«Valid» ∧ (-9223372036854775808 ≤ c ∧ c ≤ 9223372036854775807)

`

const (
	intType  = "Int"
	nodeType = "GoRecords.«NodePointer»"
	treeType = "GoRecords.«TreePointer»"
)

func wrapInt(e string) string { return "(BitVec.ofInt 64 (" + e + ")).toInt" }

var handModels = []handModel{
	// if n <= 1 { return 1 }; return n * Fact(n-1)
	{name: "Fact", params: "(n : Int)", types: intType, result: intType,
		body: `(if n ≤ 1 then (.done 1) else SELF(` + wrapInt("n - 1") + `; r => (.done ` + wrapInt("n * r") + `)))`},
	{name: "Fib", params: "(n : Int)", types: intType, result: intType,
		body: `(if n < 2 then (.done n) else SELF(` + wrapInt("n - 1") + `; r => SELF(` + wrapInt("n - 2") + `; q => (.done ` + wrapInt("r + q") + `))))`},
	// if b == 0 { return a }; return GCD(b, a%b)
	{name: "GCD", params: "(a b : Int)", types: intType + " → " + intType, result: intType,
		body: `(if b = 0 then (.done a) else (if b ≠ 0 then SELF(b ` + wrapInt("Int.tmod a b") + `; r => (.done r)) else .panic))`},
	// if n == 0 { return 0 }; return Down(n-1)
	{name: "Down", params: "(n : Int)", types: intType, result: intType,
		body: `(if n = 0 then (.done 0) else SELF(` + wrapInt("n - 1") + `; r => (.done r)))`},
	// The same for a uint
	{name: "Unsigned", params: "(n : BitVec 64)", types: "BitVec 64", result: intType,
		body: `(if n = 0#64 then (.done 0) else SELF((n - 1#64); r => (.done r)))`},
	{name: "Size", params: "(t : " + treeType + ")", types: treeType, result: intType,
		body: `(if (!t.«f_NonNil») then (.done 0) else SELF(t.«f_Value».«f_Left»; r => SELF(t.«f_Value».«f_Right»; q => (.done ` + wrapInt(wrapInt("1 + r")+" + q") + `))))`},
	{name: "Depth", params: "(t : " + treeType + ")", types: treeType, result: intType,
		body: `(if (!t.«f_NonNil») then (.done 0) else SELF(t.«f_Value».«f_Left»; r => SELF(t.«f_Value».«f_Right»; q => (if r > q then (.done ` + wrapInt("1 + r") + `) else (.done ` + wrapInt("1 + q") + `)))))`},
	{name: "Sum", params: "(t : " + treeType + ")", types: treeType, result: intType,
		body: `(if (!t.«f_NonNil») then (.done 0) else SELF(t.«f_Value».«f_Left»; r => SELF(t.«f_Value».«f_Right»; q => (.done ` + wrapInt(wrapInt("t.«f_Value».«f_V» + r")+" + q") + `))))`},
	{name: "Contains", params: "(t : " + treeType + ") (v : Int)", types: treeType + " → " + intType, result: "Bool",
		body: `(if (!t.«f_NonNil») then (.done false) else (if v = t.«f_Value».«f_V» then (.done true) else (if v < t.«f_Value».«f_V» then SELF(t.«f_Value».«f_Left» v; r => (.done r)) else SELF(t.«f_Value».«f_Right» v; r => (.done r)))))`},
	{name: "Insert", params: "(t : " + treeType + ") (v : Int)", types: treeType + " → " + intType, result: treeType,
		body: `(if (!t.«f_NonNil») then (.done (GoRecords.«TreePointer».«of» (GoRecords.«Tree».mk .null .null v))) else ` +
			`(if v < t.«f_Value».«f_V» then SELF(t.«f_Value».«f_Left» v; r => (.done (GoRecords.«TreePointer».«of» (GoRecords.«Tree».mk r t.«f_Value».«f_Right» t.«f_Value».«f_V»)))) else ` +
			`(if v > t.«f_Value».«f_V» then SELF(t.«f_Value».«f_Right» v; r => (.done (GoRecords.«TreePointer».«of» (GoRecords.«Tree».mk t.«f_Value».«f_Left» r t.«f_Value».«f_V»)))) else (.done t))))`},
	// if n == nil { return 0 }; return 1 + n.Next.Length()
	{name: "Length", params: "(l : " + nodeType + ")", types: nodeType, result: intType,
		body: `(if (!l.«f_NonNil») then (.done 0) else SELF(l.«f_Value».«f_Next»; r => (.done ` + wrapInt("1 + r") + `)))`},
	{name: "Append", params: "(l : " + nodeType + ") (v : Int)", types: nodeType + " → " + intType, result: nodeType,
		body: `(if (!l.«f_NonNil») then (.done (GoRecords.«NodePointer».«of» (GoRecords.«Node».mk v .null))) else SELF(l.«f_Value».«f_Next» v; r => (.done (GoRecords.«NodePointer».«of» (GoRecords.«Node».mk l.«f_Value».«f_Val» r)))))`},
	// for n := l; n != nil; n = n.Next { c++ }
	{name: "Len", params: "(l : " + nodeType + ")", types: nodeType, result: intType, state: nodeType + "; " + intType, entry: "l 0",
		body: `(if s0.«f_NonNil» then (.next s0.«f_Value».«f_Next» ` + wrapInt("1 + s1") + `) else (.done s1))`},
	{name: "Has", params: "(l : " + nodeType + ") (v : Int)", types: nodeType + " → " + intType, result: "Bool", state: nodeType, entry: "l",
		body: `(if s0.«f_NonNil» then (if s0.«f_Value».«f_Val» = v then (.done true) else (.next s0.«f_Value».«f_Next»)) else (.done false))`},
	{name: "Total", params: "(l : " + nodeType + ")", types: nodeType, result: intType, state: nodeType + "; " + intType, entry: "l 0",
		body: `(if s0.«f_NonNil» then (.next s0.«f_Value».«f_Next» ` + wrapInt("s0.«f_Value».«f_Val» + s1") + `) else (.done s1))`},
	{name: "Reverse", params: "(l : " + nodeType + ")", types: nodeType, result: nodeType, state: nodeType + "; " + nodeType, entry: "l .null",
		body: `(if s0.«f_NonNil» then (.next s0.«f_Value».«f_Next» (GoRecords.«NodePointer».«of» (GoRecords.«Node».mk s0.«f_Value».«f_Val» s1))) else (.done s1))`},
	// if l == nil { return 0 }, and then the loop of Len
	{name: "Guarded", params: "(l : " + nodeType + ")", types: nodeType, result: intType, state: nodeType + "; " + intType, entry: "(if (!l.«f_NonNil») then (.done 0) else (.next l 0))",
		body: `(if s0.«f_NonNil» then (.next s0.«f_Value».«f_Next» ` + wrapInt("1 + s1") + `) else (.done s1))`},
	// if n == nil { return 0 }; return n.Val + Added(n.Next)
	{name: "Added", params: "(l : " + nodeType + ")", types: nodeType, result: intType,
		body: `(if (!l.«f_NonNil») then (.done 0) else SELF(l.«f_Value».«f_Next»; r => (.done ` + wrapInt("l.«f_Value».«f_Val» + r") + `)))`},
	// for n := l; n != nil; n = n.Next { out = append(out, n.Val) }
	{name: "Values", params: "(l : " + nodeType + ")", types: nodeType, result: "List Int", state: nodeType + "; List Int", entry: "l []",
		body: `(if s0.«f_NonNil» then (.next s0.«f_Value».«f_Next» (s1 ++ [s0.«f_Value».«f_Val»])) else (.done s1))`},
	// return &Node{v, l}
	{name: "Push", params: "(l : " + nodeType + ") (v : Int)", types: nodeType + " → " + intType, result: nodeType,
		body: `(GoRecords.«NodePointer».«of» (GoRecords.«Node».mk v l))`},
}

// expandCalls writes out the calls that start with the name in s.
func expandCalls(s, name string, call func(args string) string) string {
	for {
		at := strings.Index(s, name+"(")
		if at < 0 {
			return s
		}
		depth, sep, end := 0, 0, 0
		for i := at + len(name); end == 0; i++ {
			switch s[i] {
			case '(':
				depth++
			case ')':
				if depth--; depth == 0 {
					end = i
				}
			case ';':
				if depth == 1 && sep == 0 {
					sep = i
				}
			}
		}
		v, rest, _ := strings.Cut(strings.TrimSpace(s[sep+1:end]), " => ")
		s = s[:at] + "(Vergo.Run.bind (" + call(s[at+len(name)+1:sep]) + ") (fun " + v + " => " + rest + ") .panic .exhausted)" + s[end+1:]
	}
}

const handStep = `inductive Step where
  | next%s
  | done (r : %s)
  | invalid | panic | exhausted
  deriving DecidableEq, Repr

`

func (m handModel) render() string {
	var args []string
	for _, p := range strings.Split(strings.Trim(m.params, "()"), ") (") {
		names, _, _ := strings.Cut(p, " : ")
		args = append(args, strings.Fields(names)...)
	}
	call := strings.Join(args, " ")
	head := "set_option linter.unusedVariables false in\n"
	if m.state == "" && !strings.Contains(m.body, "SELF(") {
		return head + "def implementation " + m.params + " : " + m.result + " :=\n  " + m.body + "\n"
	}
	ran := func(name string) string {
		return "def " + name + " : Step → Vergo.Run (" + m.result + ")\n  | .done r0 => .done r0\n  | .panic => .panic\n  | _ => .exhausted\n\n"
	}
	if m.state == "" {
		body := expandCalls(m.body, "SELF", func(args string) string { return "ranSelf (recur " + args + ")" })
		blanks := strings.Repeat(", _", len(args))
		return fmt.Sprintf(handStep, "", m.result) + ran("ranSelf") +
			head + "def invoke (recur : " + m.types + " → Step) " + m.params + " (fuel : Nat) : Step :=\n  " + body + "\n\n" +
			"def runRec : Nat → " + m.types + " → Step\n  | 0" + blanks + " => .exhausted\n  | d+1, " + strings.Join(args, ", ") + " => invoke (runRec d) " + call + " (d+1)\n\n" +
			head + "def implementation " + m.params + " (fuel : Nat) : Step := runRec fuel " + call + "\n"
	}
	var fields, states, next, types string
	for i, t := range strings.Split(m.state, "; ") {
		fields += fmt.Sprintf(" (s%d : %s)", i, t)
		states += fmt.Sprintf(", s%d", i)
		next += fmt.Sprintf(" a%d", i)
		types += t + " → "
	}
	entry := m.entry
	if !strings.HasPrefix(entry, "(") {
		entry = "(.next " + entry + ")"
	}
	return fmt.Sprintf(handStep, fields, m.result) +
		head + "def step " + m.params + fields + " : Step :=\n  " + m.body + "\n\n" +
		head + "def entry " + m.params + " : Step :=\n  " + entry + "\n\n" +
		"def run " + m.params + " : Nat → " + types + "Step\n  | 0" + strings.Repeat(", _", strings.Count(m.state, ";")+1) + " => .exhausted\n" +
		"  | f+1" + states + " =>\n    match step " + call + strings.ReplaceAll(states, ",", "") + " with\n    | .next" + next + " => run " + call + " f" + next + "\n    | other => other\n\n" +
		head + "def implementation " + m.params + " (fuel : Nat) : Step :=\n  match entry " + call + " with\n  | .next" + next + " => run " + call + " fuel" + next + "\n  | other => other\n"
}

// A handRule is a rule about the functions in calls.
type handRule struct {
	name   string
	calls  []string
	params string
	body   string
}

func (r handRule) render() (model, contract string) {
	var out strings.Builder
	out.WriteString(handSupport)
	for i, name := range r.calls {
		for _, m := range handModels {
			if m.name != name {
				continue
			}
			if i == 0 {
				out.WriteString(handTypes)
			}
			fmt.Fprintf(&out, "namespace Callee%d\ndef indexLimit : Int := 9223372036854775808\n%s\nend Callee%[1]d\n\n", i, m.render())
		}
	}
	out.WriteString("def indexLimit : Int := 9223372036854775808\n" + fmt.Sprintf(handStep, "", "Bool"))
	body := r.body
	for i, name := range r.calls {
		for _, m := range handModels {
			if m.name == name && (m.state != "" || strings.Contains(m.body, "SELF(")) {
				fmt.Fprintf(&out, "def ran%d : Callee%[1]d.Step → Vergo.Run (%s)\n  | .done r0 => .done r0\n  | .panic => .panic\n  | _ => .exhausted\n\n", i, m.result)
			}
		}
		fun := fmt.Sprintf("FUN%d", i)
		body = expandCalls(body, fun, func(args string) string { return fmt.Sprintf("ran%d (Callee%[1]d.implementation %s fuel)", i, args) })
	}
	out.WriteString("set_option linter.unusedVariables false in\ndef implementation " + r.params + " (fuel : Nat) : Step :=\n  " + body + "\n")
	var domain, names strings.Builder
	for _, p := range strings.Split(strings.Trim(r.params, "()"), ") (") {
		vars, t, _ := strings.Cut(p, " : ")
		for _, v := range strings.Fields(vars) {
			names.WriteString(" " + v)
			if t == intType {
				fmt.Fprintf(&domain, "  (-9223372036854775808 ≤ %s ∧ %[1]s ≤ 9223372036854775807) →\n", v)
			} else if strings.HasPrefix(t, "GoRecords.") {
				fmt.Fprintf(&domain, "  (%s.«Valid» ∧ %[1]s.«nodes» < 72057594037927936) →\n", v)
			}
		}
	}
	return out.String(), "import Model\n\ndef Contract : Prop :=\n  ∀ " + r.params + ",\n" + domain.String() + "  ∃ fuel, implementation" + names.String() + " fuel = .done true\n"
}

const (
	treeParam = "(t : " + treeType + ")"
	nodeParam = "(l : " + nodeType + ")"
)

var handRules = []handRule{
	{"Fact5", []string{"Fact"}, "(z : Int)", `FUN0(5; r => (.done (decide (r = 120))))`},
	{"FactPositive", []string{"Fact"}, "(n : Int)", `(if n < 0 then (.done true) else (if n > 20 then (.done true) else FUN0(n; r => (.done (decide (r ≥ 1))))))`},
	{"FactEnds", []string{"Fact"}, "(n : Int)", `FUN0(n; r => FUN0(n; q => (.done (decide (r = q)))))`},
	{"FalseFactPositive", []string{"Fact"}, "(n : Int)", `(if n < 0 then (.done true) else FUN0(n; r => (.done (decide (r ≥ 1)))))`},
	{"Fib10", []string{"Fib"}, "(z : Int)", `FUN0(10; r => (.done (decide (r = 55))))`},
	{"FibPositive", []string{"Fib"}, "(n : Int)", `(if n < 0 then (.done true) else (if n > 15 then (.done true) else FUN0(n; r => (.done (decide (r ≥ 0))))))`},
	{"FibEnds", []string{"Fib"}, "(n : Int)", `FUN0(n; r => (.done (decide (r = r))))`},
	{"GCDPositive", []string{"GCD"}, "(a b : Int)", `(if b ≤ 0 then (.done true) else (if a < 0 then (.done true) else FUN0(a b; r => (.done (decide (r ≥ 1))))))`},
	{"GCDSmall", []string{"GCD"}, "(a b : Int)", `(if b ≤ 0 then (.done true) else (if a < 0 then (.done true) else FUN0(a b; r => (.done (decide (r ≤ b))))))`},
	{"FalseGCD", []string{"GCD"}, "(a b : Int)", `(if b ≤ 0 then (.done true) else (if a < 0 then (.done true) else FUN0(a b; r => (.done (decide (r < b))))))`},
	{"DownEnds", []string{"Down"}, "(n : Int)", `(if n < 0 then (.done true) else FUN0(n; r => (.done (decide (r = 0)))))`},
	{"UnsignedEnds", []string{"Unsigned"}, "(n : BitVec 64)", `FUN0(n; r => (.done (decide (r = 0))))`},
	{"SizePositive", []string{"Size"}, treeParam, `FUN0(t; r => (.done (decide (r ≥ 0))))`},
	{"SizeZero", []string{"Size"}, treeParam, `FUN0(t; r => (.done (decide ((decide (r = 0)) = (!t.«f_NonNil»)))))`},
	{"DepthSize", []string{"Depth", "Size"}, treeParam, `FUN0(t; r => FUN1(t; q => (.done (decide (r ≤ q)))))`},
	{"FalseSizeDepth", []string{"Size", "Depth"}, treeParam, `FUN0(t; r => FUN1(t; q => (.done (decide (r = q)))))`},
	{"ContainsNil", []string{"Contains"}, "(v : Int)", `FUN0(.null v; r => (.done (!r)))`},
	{"SumEqual", []string{"Sum"}, "(t u : " + treeType + ")", `(if t = u then FUN0(t; r => FUN0(u; q => (.done (decide (r = q))))) else (.done true))`},
	{"LenPositive", []string{"Len"}, nodeParam, `FUN0(l; r => (.done (decide (r ≥ 0))))`},
	{"LenZero", []string{"Len"}, nodeParam, `FUN0(l; r => (.done (decide ((decide (r = 0)) = (!l.«f_NonNil»)))))`},
	{"PushLen", []string{"Len", "Push"}, nodeParam + " (v : Int)", `FUN0((Callee1.implementation l v); r => FUN0(l; q => (.done (decide (r = ` + wrapInt("1 + q") + `)))))`},
	{"FalsePushLen", []string{"Len", "Push"}, nodeParam + " (v : Int)", `FUN0((Callee1.implementation l v); r => FUN0(l; q => (.done (decide (r = q)))))`},
	{"LengthLen", []string{"Length", "Len"}, nodeParam, `FUN0(l; r => FUN1(l; q => (.done (decide (r = q)))))`},
	{"PushHas", []string{"Has", "Push"}, nodeParam + " (v : Int)", `FUN0((Callee1.implementation l v) v; r => (.done r))`},
	{"PushTotal", []string{"Total", "Push"}, nodeParam + " (v : Int)", `FUN0((Callee1.implementation l v); r => FUN0(l; q => (.done (decide (r = ` + wrapInt("q + v") + `)))))`},
	{"FalsePushTotal", []string{"Total", "Push"}, nodeParam + " (v : Int)", `FUN0((Callee1.implementation l v); r => FUN0(l; q => (.done (decide (r = q)))))`},
	{"AddedTotal", []string{"Added", "Total"}, nodeParam, `FUN0(l; r => FUN1(l; q => (.done (decide (r = q)))))`},
	{"ValuesLen", []string{"Values", "Len"}, nodeParam, `FUN0(l; r => FUN1(l; q => (.done (decide ((r.length : Int) = q)))))`},
	{"GuardedPositive", []string{"Guarded"}, nodeParam, `FUN0(l; r => (.done (decide (r ≥ 0))))`},
	{"GuardedLen", []string{"Guarded", "Len"}, nodeParam, `FUN0(l; r => FUN1(l; q => (.done (decide (r = q)))))`},
	{"ReverseLen", []string{"Len", "Reverse"}, nodeParam, `FUN1(l; m => FUN0(m; r => FUN0(l; q => (.done (decide (r = q))))))`},
	{"AppendLength", []string{"Length", "Append"}, nodeParam + " (v : Int)", `FUN1(l v; m => FUN0(m; r => FUN0(l; q => (.done (decide (r = ` + wrapInt("1 + q") + `))))))`},
	{"AppendHas", []string{"Has", "Append"}, nodeParam + " (v : Int)", `FUN1(l v; m => FUN0(m v; r => (.done r)))`},
	{"InsertContains", []string{"Contains", "Insert"}, treeParam + " (v : Int)", `FUN1(t v; m => FUN0(m v; r => (.done r)))`},
	{"InsertKeeps", []string{"Contains", "Insert"}, treeParam + " (v w : Int)", `FUN1(t v; m => FUN0(t w; r => (if r then FUN0(m w; q => (.done q)) else (.done true))))`},
	{"InsertSize", []string{"Size", "Insert"}, treeParam + " (v : Int)", `FUN1(t v; m => FUN0(m; r => FUN0(t; q => (.done (decide (r ≤ ` + wrapInt("1 + q") + `))))))`},
	{"FalseInsertSize", []string{"Size", "Insert"}, treeParam + " (v : Int)", `FUN1(t v; m => FUN0(m; r => FUN0(t; q => (.done (decide (r = ` + wrapInt("1 + q") + `))))))`},
	{"FalseInsertContains", []string{"Contains", "Insert"}, treeParam + " (v w : Int)", `FUN1(t v; m => FUN0(m w; r => (.done r)))`},
}

// handAudit checks a proof. These models are not translated from Go, so there is
// nothing that they agree with.
const handAudit = "import Proof\ntheorem checked : Contract.Contract := Proof.proved\n#print axioms checked\n"

// narrow turns a model for 64 bits into one for 32 bits.
var narrow = strings.NewReplacer("ofInt 64", "ofInt 32", "9223372036854775808", "2147483648", "9223372036854775807", "2147483647", "72057594037927936", "268435456")

// narrowRules are the rules to prove for 32 bits too.
var narrowRules = []string{"GCDPositive", "PushLen", "PushTotal", "InsertSize", "FalsePushLen"}

// TestHandModels writes the models to the directory in VERGO_HAND_MODELS.
func TestHandModels(t *testing.T) {
	dir := os.Getenv("VERGO_HAND_MODELS")
	if dir == "" {
		t.Skip("VERGO_HAND_MODELS is not set")
	}
	for _, r := range handRules {
		model, contract := r.render()
		proof, _ := withRecursion(model, loopProof(model, 0, false), nil)
		ms, err := project(64, model, contract, "import Contract\n", nil, false)
		if err != nil {
			t.Fatal(err)
		}
		at := filepath.Join(dir, r.name)
		if err := os.MkdirAll(at, 0o755); err != nil {
			t.Fatal(err)
		}
		for name, text := range map[string]string{"Model.lean": model, "Contract.lean": ms[2].Source, "Proof.lean": proofSource(proof, "")} {
			if err := os.WriteFile(filepath.Join(at, name), []byte(text), 0o644); err != nil {
				t.Fatal(err)
			}
		}
	}
}

func TestRecursionRules(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean is not installed")
	}
	only := os.Getenv("VERGO_HAND_RULE")
	var wg sync.WaitGroup
	slots := make(chan struct{}, 2)
	rules := slices.Clone(handRules)
	for _, r := range handRules {
		if slices.Contains(narrowRules, r.name) {
			r.name += "32"
			rules = append(rules, r)
		}
	}
	for _, r := range rules {
		if only != "" && only != r.name {
			continue
		}
		wg.Go(func() {
			slots <- struct{}{}
			defer func() { <-slots }()
			model, contract := r.render()
			bits := 64
			if strings.HasSuffix(r.name, "32") {
				model, contract, bits = narrow.Replace(model), narrow.Replace(contract), 32
			}
			proof, library := withRecursion(model, loopProof(model, 0, false), loopModuleNamed(loopNeeds{}))
			compiled, err := library()
			if err != nil {
				t.Error(err)
				return
			}
			start := time.Now()
			ms, err := project(bits, model, contract, "import Contract\n", nil, false)
			if err != nil {
				t.Error(err)
				return
			}
			ms[len(ms)-1].Source = handAudit
			_, output, _, err := check.RunAndInspectGoRule(context.Background(), ms, check.GoRuleOptions{Limit: ruleTimeLimit, Fallback: &check.Fallback{
				Module:  check.Module{Name: "Proof", Source: proofSource(proof, "")},
				Library: func() (check.Compiled, error) { return compiled, nil },
			}})
			took := time.Since(start).Round(time.Second / 10)
			switch proved := err == nil; {
			case proved == strings.HasPrefix(r.name, "False"):
				t.Errorf("%s: proved %v after %s\n%s", r.name, proved, took, shorten(output))
			case !proved && !strings.Contains(output, noProof):
				t.Errorf("%s after %s: %v\n%s", r.name, took, err, output)
			default:
				t.Logf("%s: proved %v in %s", r.name, proved, took)
			}
		})
	}
	wg.Wait()
}

// TestLinkedRules proves rules about linked types without a loop or a self call,
// which have no fuel.
func TestLinkedRules(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean is not installed")
	}
	const outcome = "inductive Outcome where\n  | done (r : Bool)\n  | panic\n  deriving DecidableEq\n"
	for _, c := range []struct{ name, types, result, body, want string }{
		{"PushValue", "", "Bool", `decide ((GoRecords.«NodePointer».«of» (GoRecords.«Node».mk v l)).«f_Value».«f_Val» = v)`, "true"},
		{"PushNotNil", "", "Bool", `(GoRecords.«NodePointer».«of» (GoRecords.«Node».mk v l)).«f_NonNil»`, "true"},
		{"Next", outcome, "Outcome", `(if (!l.«f_NonNil») then .done true else (if l.«f_NonNil» then .done (decide (l.«f_Value».«f_Val» ≤ 9223372036854775807)) else .panic))`, ".done true"},
		{"FalseNotNil", "", "Bool", `l.«f_NonNil»`, "true"},
		{"FalsePanic", outcome, "Outcome", `(if l.«f_NonNil» then .done true else .panic)`, ".done true"},
	} {
		params := nodeParam + " (v : Int)"
		model := handSupport + handTypes + c.types + "set_option linter.unusedVariables false in\ndef implementation " + params + " : " + c.result + " :=\n  " + c.body + "\n"
		contract := "import Model\n\ndef Contract : Prop :=\n  ∀ " + params + ",\n  (l.«Valid» ∧ l.«nodes» < 72057594037927936) →\n" +
			"  (-9223372036854775808 ≤ v ∧ v ≤ 9223372036854775807) →\n  implementation l v = " + c.want + "\n"
		proof, library := arithmeticProof(model, contract)
		proof, library = withLinkedTypes(model, proof, library)
		ms, err := project(64, model, contract, quickProof(model, contract), nil, false)
		if err != nil {
			t.Fatal(err)
		}
		ms[len(ms)-1].Source = handAudit
		start := time.Now()
		_, output, _, err := check.RunAndInspectGoRule(context.Background(), ms, check.GoRuleOptions{Limit: ruleTimeLimit, Fallback: &check.Fallback{
			After: noProof, Module: check.Module{Name: "Proof", Source: proofSource(proof, "")}, Library: library,
		}})
		if proved := err == nil; proved == strings.HasPrefix(c.name, "False") || !proved && !strings.Contains(output, noProof) {
			t.Errorf("%s: %v\n%s", c.name, err, shorten(output))
		}
		t.Logf("%s in %s", c.name, time.Since(start).Round(time.Second/10))
	}
}

const recursiveSource = `package pay

func DivMod(a, b int) (int, int) {
	if a < b {
		return 0, a
	}
	q, r := DivMod(a-b, b)
	return q + 1, r
}

func Pow(b uint64, e uint) uint64 {
	if e == 0 {
		return 1
	}
	h := Pow(b, e/2)
	if e%2 == 0 {
		return h * h
	}
	return h * h * b
}

func SumSlice(xs []int) int {
	if len(xs) == 0 {
		return 0
	}
	return xs[0] + SumSlice(xs[1:])
}

func CountSlice(xs []int, v int) int {
	if len(xs) == 0 {
		return 0
	}
	c := CountSlice(xs[1:], v)
	if xs[0] == v {
		c++
	}
	return c
}

func HasSlice(xs []int, v int) bool {
	if len(xs) == 0 {
		return false
	}
	return xs[0] == v || HasSlice(xs[1:], v)
}

func AllPositive(xs []int, i int) bool {
	if i >= len(xs) {
		return true
	}
	return xs[i] > 0 && AllPositive(xs, i+1)
}

func Halve(n int32) int32 {
	if n <= 1 {
		return 0
	}
	return 1 + Halve(n/2)
}

func Halve8(n int8) int8 {
	if n <= 1 {
		return 0
	}
	return 1 + Halve8(n/2)
}

func Wide(n int32) int32 {
	if n <= 0 {
		return 0
	}
	return n + Wide(n/2)
}

func Bits32(n uint32) int {
	if n == 0 {
		return 0
	}
	return int(n&1) + Bits32(n>>1)
}

func SumDigits(n uint32) uint32 {
	if n < 10 {
		return n
	}
	return n%10 + SumDigits(n/10)
}
`

const recursiveTests = `package pay

func RulePow(b uint64) bool    { return Pow(b, 0) == 1 }
func RulePowTwo(b uint64) bool { return Pow(b, 2) == b*b }
func RuleDivMod(a, b int) bool {
	if a < 0 || b <= 0 {
		return true
	}
	_, r := DivMod(a, b)
	return r >= 0 && r < b
}
func RuleSumEmpty(_ int) bool   { return SumSlice(nil) == 0 }
func RuleSumOne(x int) bool     { return SumSlice([]int{x}) == x }
func RuleSumRest(xs []int) bool { return len(xs) == 0 || SumSlice(xs) == xs[0]+SumSlice(xs[1:]) }
func RuleCountSlice(xs []int, v int) bool {
	return CountSlice(xs, v) >= 0 && CountSlice(xs, v) <= len(xs)
}
func RuleHasCount(xs []int, v int) bool { return HasSlice(xs, v) == (CountSlice(xs, v) > 0) }
func RuleAllPositive(xs []int) bool     { return len(xs) == 0 || !AllPositive(xs, 0) || xs[0] > 0 }
func RuleHalve(n int32) bool            { return Halve(n) >= 0 }
func RuleBits(n uint32) bool            { return Bits32(n) >= 0 && Bits32(n) <= int(n) }
func RuleSumDigits(n uint32) bool       { return SumDigits(n) <= n }
func RuleFalsePow(b uint64) bool        { return Pow(b, 1) == b && b != 918273645918273645 }
func RuleFalseDivMod(a, b int) bool {
	if a < 0 || b <= 0 {
		return true
	}
	q, r := DivMod(a, b)
	return r < b && !(q == 918273645 && r == 77)
}
func RuleFalseDivZero(a, b int) bool {
	if a < 0 || b < 0 {
		return true
	}
	_, r := DivMod(a, b)
	return r >= 0
}
func RuleFalseSum(a, b int) bool {
	return SumSlice([]int{a, b}) == a+b && !(a == 918273645 && b == -918273645)
}
func RuleFalseCount(xs []int, v int) bool {
	return CountSlice(xs, v) <= len(xs) && !(CountSlice(xs, v) == 2 && v == 918273645)
}
func RuleFalseHas(xs []int, v int) bool {
	return HasSlice(xs, v) == (CountSlice(xs, v) > 0 && v != 918273645)
}
func RuleFalseHalve(n int32) bool         { return Halve(n) >= 0 && Halve(n) < 30 }
func RuleFalseWide(n int32) bool          { return Wide(n) >= 0 }
func RuleFalsePanic(xs []int, i int) bool { return AllPositive(xs, i) || true }
`

// These rules are about functions on numbers and slices that call themselves.
// Each false one is false only for a few inputs, or for one where the code panics.
func TestRecursiveCode(t *testing.T) {
	proveRules(t, recursiveSource, recursiveTests, 21)
}

const linkedSource = `package pay

type Node struct {
	Val  int
	Next *Node
}

type Tree struct {
	Key         int
	Left, Right *Tree
}

type Stack struct {
	Top *Node
	N   int
}

func Sum(n *Node) int {
	if n == nil {
		return 0
	}
	return n.Val + Sum(n.Next)
}

func SumTo(n *Node, acc int) int {
	if n == nil {
		return acc
	}
	return SumTo(n.Next, acc+n.Val)
}

func Count(n *Node, v int) int {
	if n == nil {
		return 0
	}
	if n.Val == v {
		return 1 + Count(n.Next, v)
	}
	return Count(n.Next, v)
}

func Length(n *Node) int {
	if n == nil {
		return 0
	}
	return 1 + Length(n.Next)
}

func Has(n *Node, v int) bool {
	if n == nil {
		return false
	}
	return n.Val == v || Has(n.Next, v)
}

func Max(n *Node) int {
	if n == nil {
		return 0
	}
	return max(n.Val, Max(n.Next))
}

func Last(n *Node) int {
	if n == nil {
		return 0
	}
	if n.Next == nil {
		return n.Val
	}
	return Last(n.Next)
}

func Append(a, b *Node) *Node {
	if a == nil {
		return b
	}
	return &Node{a.Val, Append(a.Next, b)}
}

func Reverse(n *Node) *Node {
	var out *Node
	for ; n != nil; n = n.Next {
		out = &Node{n.Val, out}
	}
	return out
}

func Without(n *Node, v int) *Node {
	if n == nil {
		return nil
	}
	if n.Val == v {
		return Without(n.Next, v)
	}
	return &Node{n.Val, Without(n.Next, v)}
}

func Finds(n *Node, v int) bool {
	for ; n != nil; n = n.Next {
		if n.Val == v {
			return true
		}
	}
	return false
}

func Double(n *Node) *Node {
	if n == nil {
		return nil
	}
	return &Node{2 * n.Val, Double(n.Next)}
}

func Mirror(t *Tree) *Tree {
	if t == nil {
		return nil
	}
	return &Tree{t.Key, Mirror(t.Right), Mirror(t.Left)}
}

func (t *Tree) Sum() int {
	if t == nil {
		return 0
	}
	return t.Key + t.Left.Sum() + t.Right.Sum()
}

func (t *Tree) Size() int {
	if t == nil {
		return 0
	}
	return 1 + t.Left.Size() + t.Right.Size()
}

func (s Stack) Push(v int) Stack { return Stack{&Node{v, s.Top}, s.N + 1} }
func (s Stack) Pop() (Stack, int) {
	if s.Top == nil {
		return s, 0
	}
	return Stack{s.Top.Next, s.N - 1}, s.Top.Val
}
func (s Stack) Len() int { return Length(s.Top) }
`

const linkedTests = `package pay

func RuleSumTo(n *Node) bool             { return SumTo(n, 0) == Sum(n) }
func RuleSumToAny(n *Node, acc int) bool { return SumTo(n, acc) == acc+Sum(n) }
func RuleSumReverse(n *Node) bool        { return Sum(Reverse(n)) == Sum(n) }
func RuleHasReverse(n *Node, v int) bool { return Has(Reverse(n), v) == Has(n, v) }
func RuleMaxReverse(n *Node) bool        { return Max(Reverse(n)) == Max(n) }
func RuleSumBothWays(a, b *Node) bool    { return Sum(Append(a, b)) == Sum(Append(b, a)) }
func RuleLastAppend(n *Node, v int) bool { return Last(Append(n, &Node{v, nil})) == v }
func RuleDoubleSum(n *Node) bool         { return Sum(Double(n)) == 2*Sum(n) }
func RuleMirrorSum(t *Tree) bool         { return Mirror(t).Sum() == t.Sum() }
func RuleStackPop(s Stack, v int) bool   { p, x := s.Push(v).Pop(); return x == v && p.Len() == s.Len() }
func RuleWithoutKeeps(n *Node, v, w int) bool {
	return v == w || Finds(Without(n, v), w) == Finds(n, w)
}
func RuleFalseWithout(n *Node, v, w int) bool { return Finds(Without(n, v), w) == Finds(n, w) }
func RuleFalseKeeps(n *Node, v, w int) bool {
	return v == w || Finds(Without(n, v), w) == (Finds(n, w) && w != 918273645)
}
func RuleFalsePush(n *Node, v int) bool {
	return Length(&Node{v, n}) == Length(n)+1 && !(Length(n) == 3 && v == 918273645)
}
func RuleFalseSumTo(n *Node) bool { return SumTo(n, 0) == Sum(n) && Sum(n) != 918273645 }
func RuleFalseCount(n *Node, v int) bool {
	return Count(n, v) <= Length(n) && !(v == 918273645 && Count(n, v) == 2)
}
func RuleFalseReverse(n *Node, v int) bool {
	return Has(Reverse(n), v) == (Has(n, v) && v != 555666777)
}
func RuleFalseLast(n *Node, v int) bool {
	return Last(Append(n, &Node{v, nil})) == v && !(v == 918273645 && Length(n) == 3)
}
func RuleFalseMirror(t *Tree) bool {
	return Mirror(t).Sum() == t.Sum() && !(t.Size() == 3 && t.Sum() == 918273645)
}
func RuleFalseSumToAny(n *Node, acc int) bool {
	return SumTo(n, acc) == acc+Sum(n) && !(acc == 918273645 && Length(n) == 3)
}
`

// These rules are about functions on lists and trees. Some of them hold only
// because of what the same functions do with other lists.
func TestLinkedCode(t *testing.T) {
	proveRules(t, linkedSource, linkedTests, 20)
}
