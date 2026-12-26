package core

import (
	"go/types"
	"strings"
)

// Selection describes the Go declaration being probed. A forwarding wrapper
// may lower to a specialized helper, whose type arguments belong to the helper.
type Selection struct {
	ConcreteSelector string `json:"concrete_selector,omitempty"`
	Provenance       string `json:"provenance"`
	InlinedLoop      string `json:"inlined_loop,omitempty"`
	InlinedStorage   string `json:"inlined_storage,omitempty"`
}

// DescribeSelection says which instance of a declaration is probed. It knows only
// how many type parameters a function has, not what they allow.
func DescribeSelection(name string, arity int) Selection {
	if strings.Contains(name, "[") || arity == 0 {
		return describeInstance(name, nil)
	}
	if args := specialize(arity); args != nil {
		return describeInstance(name, typeNames(args))
	}
	return Selection{Provenance: "requires_type_arguments"}
}

// describeDeclaration is DescribeSelection for a declaration whose
// signature is known.
func describeDeclaration(name string, sig *types.Signature) Selection {
	args := defaultArguments(sig)
	if args == nil && len(signatureParameters(sig)) != 0 && !strings.Contains(name, "[") {
		return Selection{Provenance: "requires_type_arguments"}
	}
	return describeInstance(name, typeNames(args))
}

func typeNames(args []types.Type) []string {
	var names []string
	for _, arg := range args {
		names = append(names, types.TypeString(arg, nil))
	}
	return names
}

func describeInstance(name string, args []string) Selection {
	if strings.Contains(name, "[") {
		return Selection{ConcreteSelector: name, Provenance: "explicit"}
	}
	if len(args) == 0 {
		return Selection{ConcreteSelector: name, Provenance: "declaration"}
	}
	name, method, isMethod := strings.Cut(name, ".")
	if isMethod {
		method = "." + method
	}
	return Selection{ConcreteSelector: name + "[" + strings.Join(args, ",") + "]" + method, Provenance: "default"}
}

// RecordOrigins adds what lowering found out about the function.
func (s *Selection) RecordOrigins(p *Program) {
	s.InlinedLoop, s.InlinedStorage = p.InlinedLoop, p.InlinedStorage
	if s.Provenance != "explicit" && len(p.TypeArgs) != 0 && p.InlinedLoop == "" && p.InlinedStorage == "" {
		*s = describeInstance(p.Function, p.TypeArgs)
	}
}
