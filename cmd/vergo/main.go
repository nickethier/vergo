// Command vergo extracts and checks a supported Go function.
package main

import (
	"crypto/sha256"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"strconv"
	"strings"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/evidence"
	"github.com/nickethier/vergo/internal/frontend"
	"github.com/nickethier/vergo/internal/ir"
	"github.com/nickethier/vergo/internal/lean"
)

const usage = `vergo <extract|emit|validate|check|witness> -pkg . -func NAME
  -profile scalar (default), byte-loop, scan, slice-index, lower-bound or ordered
  -spec equal|index|contains|min|max  select a scan contract (slice-index implies index)
  -spec less|compare|sorted|lex|binary|add64  select an ordered profile target
  -helper-proof FILE  prove a called comparator, index or midpoint function
  extract   write validated IR JSON
  emit      write Lean source (optionally with -contract FILE -proof FILE)
  validate  prove model agreement with the quoted IR
  check     check a contract using -proof FILE with Lean
  witness   check a refutation with -contract FILE -input 100,90,18446744073709551615`

func digest(b []byte) string { return fmt.Sprintf("%x", sha256.Sum256(b)) }
func main() {
	if len(os.Args) == 1 || os.Args[1] == "-h" || os.Args[1] == "--help" {
		fmt.Println(usage)
		return
	}
	if err := run(os.Args[1:], os.Stdout); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}

func run(args []string, w io.Writer) error {
	action := args[0]
	switch action {
	case "extract", "emit", "validate", "check", "witness":
	default:
		return errors.New(usage)
	}
	f := flag.NewFlagSet(action, flag.ContinueOnError)
	profile := f.String("profile", "scalar", "scalar, byte-loop, scan, slice-index, lower-bound or ordered")
	pkg := f.String("pkg", ".", "one package")
	fn := f.String("func", "", "Go function")
	contract := f.String("contract", "", "contract JSON")
	proof := f.String("proof", "", "Lean tactic body")
	spec := f.String("spec", "", "built-in contract")
	helper := f.String("helper-proof", "", "callee proof fragment")
	input := f.String("input", "", "witness input vector")
	if err := f.Parse(args[1:]); err != nil {
		return err
	}
	if *pkg == "" || strings.HasPrefix(*pkg, "-") || strings.Contains(*pkg, "=") || *fn == "" || f.NArg() != 0 || (*input != "" && action != "witness") || (action == "witness" && *proof != "") || (action == "extract" && (*contract != "" || *proof != "")) {
		return errors.New(usage)
	}
	isScan := *profile == "scan" || *profile == "slice-index"
	isOrdered := *profile == "ordered"
	if !isScan && !isOrdered && *profile != "scalar" && *profile != "lower-bound" && *profile != "byte-loop" {
		return errors.New(usage)
	}
	if isOrdered && (*spec == "" || *contract != "" || action == "witness" || action == "check" && *proof == "" || action == "extract" && *helper != "") {
		return errors.New("ordered requires -spec for all actions and -proof for check, with no JSON contract or witness")
	}
	if !isOrdered && *spec != "" && (!isScan || *profile == "slice-index" || action == "extract" || action == "validate") {
		return errors.New("-spec requires scan check or emit")
	}
	if *profile == "slice-index" && (action == "check" || action == "emit") {
		*spec = "index"
	}
	if isScan && ((*proof != "" || *helper != "") && *spec == "" || action == "extract" && *helper != "") {
		return errors.New("scan proof requires -spec and check or emit")
	}
	if action == "validate" && (*profile == "scalar" || *helper != "" || *contract != "" || *proof != "") {
		return errors.New("validate requires a supported model without a contract or proof")
	}
	if (*profile == "lower-bound" || isScan) && (action == "witness" || *contract != "" || (action == "check" && *proof == "")) {
		return errors.New("slice profile uses a built-in contract, requires -proof for check and does not support witness")
	}
	if !isOrdered && !isScan && *helper != "" && (*profile != "lower-bound" || action == "extract") {
		return errors.New("-helper-proof requires lower-bound check or emit")
	}
	if *profile == "byte-loop" && (action == "witness" || (*proof != "" && *contract == "") || (action == "check" && (*proof == "" || *contract == ""))) {
		return errors.New("byte-loop check requires -contract and -proof, witness unsupported")
	}
	enc := json.NewEncoder(w)
	enc.SetIndent("", "  ")
	r := map[string]any{"status": "unknown", "function": *fn, "action": action, "profile": *profile}
	fail := func(err error) error {
		r["error"] = err.Error()
		if e := enc.Encode(r); e != nil {
			return e
		}
		return err
	}
	dir, err := os.Getwd()
	if err != nil {
		return fail(err)
	}
	checking := action == "check" || action == "witness" || action == "validate"
	var manifest evidence.Manifest
	if checking {
		manifest, err = evidence.Collect(dir, *pkg)
		if err != nil {
			return fail(err)
		}
		r["build"] = manifest
	}
	var source string
	if *profile != "scalar" {
		if isOrdered {
			source, err = orderedCheck(action, dir, *pkg, *fn, *spec, *proof, *helper, w, r, manifest)
		} else if isScan {
			source, err = scanLoop(action, dir, *pkg, *fn, *spec, *proof, *helper, w, r, manifest.Targets)
		} else if *profile == "byte-loop" {
			source, err = byteLoop(action, dir, *pkg, *fn, *contract, *proof, w, r, manifest.Targets)
		} else {
			source, err = search(action, dir, *pkg, *fn, *proof, *helper, w, r, manifest.Targets)
		}
		if err != nil {
			return fail(err)
		}
		if !checking {
			return nil
		}
	} else {
		p, err := frontend.Load(dir, *pkg, *fn)
		if err != nil {
			if errors.Is(err, frontend.ErrUnsupported) {
				r["status"] = "unsupported"
			}
			return fail(err)
		}
		if checking && (len(manifest.Targets) != 1 || manifest.Targets[0] != p.Package) {
			return fail(errors.New("source manifest and frontend package disagree"))
		}
		if action == "extract" {
			return enc.Encode(p)
		}
		model, err := lean.Render(p)
		if err != nil {
			return fail(err)
		}
		if action == "emit" && *contract == "" && *proof == "" {
			_, err = io.WriteString(w, model)
			return err
		}
		if *contract == "" || (*proof == "" && action != "witness") {
			return fail(errors.New(usage))
		}
		spec, err := os.ReadFile(*contract)
		if err != nil {
			return fail(err)
		}
		c, err := check.Decode(spec, p)
		if err != nil {
			return fail(err)
		}
		var tactics []byte
		var inputs []uint64
		if action == "witness" {
			inputs, err = check.Inputs(*input)
			if err != nil {
				return fail(err)
			}
			// Decimal strings survive JSON clients with only binary64 numbers.
			encoded := make([]string, len(inputs))
			for i, n := range inputs {
				encoded[i] = strconv.FormatUint(n, 10)
			}
			r["inputs"] = encoded
			value, e := ir.Eval(p, inputs)
			if errors.Is(e, ir.ErrDivideByZero) {
				r["ir_outcome"] = "divideByZero"
			} else if e != nil {
				return fail(e)
			} else {
				if p.Result == "bool" {
					r["ir_outcome"] = value == 1
				} else {
					r["ir_outcome"] = strconv.FormatUint(value, 10)
				}
			}
		} else {
			tactics, err = os.ReadFile(*proof)
			if err != nil {
				return fail(err)
			}
			r["proof_sha256"] = digest(tactics)
		}
		source, err = check.Source(model, c, string(tactics), inputs)
		if err != nil {
			return fail(err)
		}
		if action == "emit" {
			_, err = io.WriteString(w, source)
			return err
		}
		raw, _ := json.Marshal(p)
		r["package"] = p.Package
		r["ir_version"] = ir.Version
		r["ir_sha256"] = digest(raw)
		r["contract_sha256"] = digest(spec)
		r["model_sha256"] = digest([]byte(model))
	}
	r["source_lean_sha256"] = digest([]byte(source))
	version, out, err := check.Run(source)
	r["lean"] = version
	r["diagnostics"] = out
	if err != nil {
		return fail(err)
	}
	after, err := evidence.Collect(dir, *pkg)
	if err != nil {
		return fail(err)
	}
	if after.Digest != manifest.Digest {
		return fail(errors.New("build inputs changed during verification"))
	}
	for _, file := range []struct{ path, key string }{{*contract, "contract_sha256"}, {*proof, "proof_sha256"}, {*helper, "helper_proof_sha256"}} {
		path, sum := file.path, r[file.key]
		if path == "" {
			continue
		}
		data, e := os.ReadFile(path)
		if e != nil || digest(data) != sum {
			return fail(errors.New("contract or proof changed during verification"))
		}
	}
	r["status"] = "model_proved"
	if action == "validate" {
		r["status"] = "translation_validated"
	}
	if isOrdered {
		r["translation"] = "ordered_ir_model_agreement"
	} else if *profile == "byte-loop" {
		r["translation"] = "byte_ir_model_agreement"
	} else if r["certificate_sha256"] != nil {
		r["translation"] = "slice_ir_model_agreement"
	}
	if action == "witness" {
		r["status"] = "model_refuted"
	}
	return enc.Encode(r)
}
