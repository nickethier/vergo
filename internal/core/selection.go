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

func DescribeSelection(name string, arity int) Selection {
	if strings.Contains(name, "[") {
		return Selection{ConcreteSelector: name, Provenance: "explicit"}
	}
	if arity == 0 {
		return Selection{ConcreteSelector: name, Provenance: "declaration"}
	}
	args := specialize(arity)
	if args == nil {
		return Selection{Provenance: "requires_type_arguments"}
	}
	var names []string
	for _, arg := range args {
		names = append(names, types.TypeString(arg, nil))
	}
	return Selection{ConcreteSelector: name + "[" + strings.Join(names, ",") + "]", Provenance: "default"}
}

func (s *Selection) RecordOrigins(p *Program) {
	s.InlinedLoop, s.InlinedStorage = p.InlinedLoop, p.InlinedStorage
}
