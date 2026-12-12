package main

import (
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"slices"
	"strings"

	"github.com/nickethier/vergo/internal/bsearch"
	"github.com/nickethier/vergo/internal/evidence"
	"github.com/nickethier/vergo/internal/ordercmp"
	"github.com/nickethier/vergo/internal/ordered"
	"github.com/nickethier/vergo/internal/word"
)

// A unit binds one extracted body to its own model, interpreter and contract.
// The requested specification selects a lowering, never a replacement body.
type unit struct {
	pkg, signature           string
	bits                     int
	ir                       any
	model, certificate, spec string
}

func loadUnit(dir, pkg, fn, kind string) (unit, error) {
	var u unit
	var err error
	switch kind {
	case "less", "compare":
		p, e := ordercmp.Load(dir, pkg, fn)
		if e != nil {
			return u, e
		}
		if (kind == "less" && p.Result != "bool") || (kind == "compare" && p.Result != "int") {
			return u, fmt.Errorf("incompatible comparison result %s for %s", p.Result, kind)
		}
		u.pkg, u.bits, u.ir, u.signature = p.Package, p.Bits, p, "(uint64, uint64) "+p.Result
		u.model, u.certificate, err = ordercmp.Render(p)
		u.spec = ordercmp.Spec(kind)
	case "sorted", "lex":
		p, e := ordered.Load(dir, pkg, fn)
		if e != nil {
			return u, e
		}
		if (kind == "sorted" && p.Result != "bool") || (kind == "lex" && p.Result != "int") {
			return u, fmt.Errorf("incompatible slice result %s for %s", p.Result, kind)
		}
		u.pkg, u.bits, u.ir = p.Package, p.Bits, p
		u.signature = "([]uint64) bool"
		if kind == "lex" {
			u.signature = "([]uint64, []uint64) int"
		}
		u.model, u.certificate, err = ordered.Render(p)
		u.spec = ordered.Spec(kind, p.Bits)
	case "binary":
		p, e := bsearch.Load(dir, pkg, fn)
		if e != nil {
			return u, e
		}
		u.pkg, u.bits, u.ir, u.signature = p.Package, p.Bits, p, "([]uint64, uint64) (int, bool)"
		u.model, u.certificate, err = bsearch.Render(p)
		u.spec = bsearch.Spec(p.Bits)
	case "add64":
		p, e := word.Load(dir, pkg, fn)
		if e != nil {
			return u, e
		}
		u.pkg, u.bits, u.ir, u.signature = p.Package, p.Bits, p, "(uint64, uint64, uint64) (uint64, uint64)"
		u.model, u.certificate, err = word.Render(p)
		u.spec = word.Spec()
	default:
		return u, fmt.Errorf("unknown ordered specification %q", kind)
	}
	if err != nil {
		return u, err
	}
	if u.spec == "" || u.certificate == "" || !strings.HasPrefix(u.model, "import Std") {
		return u, errors.New("incomplete ordered model")
	}
	return u, nil
}

func (u unit) source(prefix, action, path string, r map[string]any) (string, error) {
	raw, err := json.Marshal(u.ir)
	if err != nil {
		return "", err
	}
	r[prefix+"ir_sha256"] = digest(raw)
	r[prefix+"model_sha256"] = digest([]byte(u.model))
	r[prefix+"certificate_sha256"] = digest([]byte(u.certificate))
	r[prefix+"specialization"] = u.signature
	source := strings.TrimPrefix(u.model, "import Std") + "\n" + u.certificate + "\n"
	if action != "validate" {
		r[prefix+"contract_sha256"] = digest([]byte(u.spec))
		source += u.spec + "\n"
	}
	if path != "" {
		proof, e := contractProof(path, prefix+"proof_sha256", r)
		if e != nil {
			return "", e
		}
		source += proof
	}
	return source, nil
}

func orderedCheck(action, dir, pkg, fn, kind, proof, helper string, w io.Writer, r map[string]any, manifest evidence.Manifest) (string, error) {
	r["spec"] = kind
	u, err := loadUnit(dir, pkg, fn, kind)
	if err != nil {
		r["status"] = "unsupported"
		return "", err
	}
	checking := action == "validate" || action == "check"
	if checking && !slices.Equal(manifest.Targets, []string{u.pkg}) {
		return "", errors.New("source manifest and frontend package disagree")
	}
	r["package"], r["int_bits"], r["ir_version"] = u.pkg, u.bits, 1
	bundle := map[string]any{"spec": kind, "program": u.ir}
	source := "import Std\n"
	goals, terms := []string{"Agreement"}, []string{"validated"}
	// The slice loaders validate the direct call target and argument order.
	// Load the actual dependency in the same build context, then prove both
	// agreements and both contracts together in a single audited declaration.
	if kind == "binary" || kind == "sorted" || kind == "lex" {
		if proof != "" && helper == "" {
			return "", errors.New("ordered slice proof requires -helper-proof for its comparator")
		}
		name, contract := "Less", "less"
		if kind == "lex" {
			name, contract = "Compare", "compare"
		}
		if checking && !slices.ContainsFunc(manifest.Packages, func(p evidence.Package) bool { return p.ImportPath == u.pkg && slices.Contains(p.Imports, "cmp") }) {
			return "", errors.New("missing cmp import in source manifest")
		}
		c, e := loadUnit(dir, "cmp", name, contract)
		if e != nil {
			r["status"] = "unsupported"
			return "", e
		}
		if c.pkg != "cmp" || c.bits != u.bits {
			return "", errors.New("comparison package or target width mismatch")
		}
		bundle["callee"] = c.ir
		r["helper"] = "cmp." + name
		body, e := c.source("helper_", action, helper, r)
		if e != nil {
			return "", e
		}
		source += "namespace Cmp\n" + body + "\nend Cmp\n"
		goals = append(goals, "Cmp.Agreement")
		terms = append(terms, "Cmp.validated")
		if helper != "" {
			goals = append(goals, "Cmp.Contract")
			terms = append(terms, "Cmp.proved")
		}
	} else if helper != "" {
		return "", errors.New("unused comparator proof")
	}
	if action == "extract" {
		return "", json.NewEncoder(w).Encode(bundle)
	}
	body, err := u.source("", action, proof, r)
	if err != nil {
		return "", err
	}
	source += body
	if proof != "" {
		goals = append(goals, "Contract")
		terms = append(terms, "proved")
	}
	if action == "validate" || proof != "" {
		rhs := strings.Join(terms, ", ")
		if len(terms) > 1 {
			rhs = "⟨" + rhs + "⟩"
		}
		source += "\ntheorem checked : " + strings.Join(goals, " ∧ ") + " := " + rhs + "\n#print axioms checked\n"
	}
	if action == "emit" {
		_, err = io.WriteString(w, source)
		return "", err
	}
	return source, nil
}
