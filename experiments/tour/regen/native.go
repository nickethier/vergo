package main

import (
	"context"
	"encoding/binary"
	"encoding/hex"
	"fmt"
	"path/filepath"
	"strings"
	"time"

	"github.com/nickethier/vergo/internal/certificate"
	"github.com/nickethier/vergo/internal/certificate/format"
	"github.com/nickethier/vergo/internal/certificate/testcases"
	"github.com/nickethier/vergo/internal/condition"
	"github.com/nickethier/vergo/internal/engine"
	"github.com/nickethier/vergo/internal/logic"
	"github.com/nickethier/vergo/internal/native"
)

func (g *gen) recordChecker() error {
	dir := filepath.Join(g.root, "internal/proofbench/testdata/scalar")
	plan, err := condition.Generate(dir, nil, nil, ".")
	if err != nil {
		return err
	}
	if err := plan.Validate(dir, nil, nil, "."); err != nil {
		return err
	}
	var goal *logic.Obligation
	var id string
	for _, root := range plan.Roots() {
		name := root.Origin.Program
		if i := strings.LastIndexByte(name, '.'); i >= 0 {
			name = name[i+1:]
		}
		if name == "RuleInverse64" && root.Claim.Spec().Width == 64 {
			goal = root.Claim
			id = root.Origin.Program
			break
		}
	}
	if goal == nil {
		return fmt.Errorf("RuleInverse64 obligation not found")
	}
	ctx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
	defer cancel()
	req := engine.Request{ID: id, Goal: goal, Budget: time.Second, Allowed: engine.Native, Policy: engine.RequireBoth}
	attempt, err := engine.Execute(ctx, req, engine.Native, native.Runner{})
	if err != nil {
		return err
	}
	if attempt.Status != engine.Candidate || attempt.Artifact == nil {
		return fmt.Errorf("native search status %s: %s", attempt.Status, attempt.Reason)
	}
	wire := attempt.Artifact.Bytes
	if _, err := certificate.Check(ctx, goal, wire); err != nil {
		return fmt.Errorf("independent check of searched certificate: %w", err)
	}
	damaged, note, err := damageCert(wire)
	if err != nil {
		return err
	}
	if _, err := certificate.Check(ctx, goal, damaged); err == nil {
		return fmt.Errorf("damaged certificate unexpectedly checked")
	}
	steps, err := decodeSteps(wire)
	if err != nil {
		return err
	}
	var malformed []Malformed
	for _, tc := range testcases.Cases() {
		if tc.Valid {
			continue
		}
		_, err := certificate.Check(ctx, tc.Goal, tc.Wire)
		msg := ""
		if err != nil {
			msg = err.Error()
		}
		malformed = append(malformed, Malformed{Name: tc.Name, Hex: hex.EncodeToString(tc.Wire), ObligationHex: hex.EncodeToString(tc.Goal.Bytes()), WantErr: msg})
		if len(malformed) >= 6 {
			break
		}
	}
	g.bundle.Checker = Checker{
		Example:        "RuleInverse64 from internal/proofbench/testdata/scalar: Add64(x, y) - y == x. This is a separate scalar example. Stop 3's Accept and Next proofs were checked by Lean. The native checker on main does not yet emit a certificate for Accept or Next.",
		ObligationHex:  hex.EncodeToString(goal.Bytes()),
		ObligationNote: "Recorded obligation bytes for RuleInverse64. The live checker confirms the certificate steps prove this obligation. It does not re-derive the obligation from Go source.",
		CertHex:        hex.EncodeToString(wire),
		DamagedHex:     hex.EncodeToString(damaged),
		DamageNote:     note,
		Steps:          steps,
		Search: Run{
			Command:  "native.Runner search RuleInverse64",
			Platform: g.platform,
			Exit:     0,
			Stdout:   fmt.Sprintf("status=%s format=%s bytes=%d", attempt.Status, attempt.Artifact.Format, len(wire)),
			Want:     "candidate",
		},
		Malformed: malformed,
	}
	return writeFile(filepath.Join(g.out, "certificate.bin"), wire)
}

func damageCert(wire []byte) ([]byte, string, error) {
	if len(wire) < format.HeaderSize+5 {
		return nil, "", fmt.Errorf("certificate too short to damage")
	}
	out := append([]byte(nil), wire...)
	// Flip the first step's first operand byte so the checker sees a different step.
	i := format.HeaderSize + 1
	out[i] ^= 0xff
	return out, "The first step's operand was changed in a prepared copy of the recorded certificate.", nil
}

func decodeSteps(wire []byte) ([]CertStep, error) {
	b := wire
	if len(b) < format.HeaderSize || string(b[:len(format.Domain)]) != format.Domain {
		return nil, fmt.Errorf("bad certificate header")
	}
	b = b[len(format.Domain)+4+32:]
	count := binary.BigEndian.Uint32(b[:4])
	b = b[4:]
	var steps []CertStep
	for i := uint32(0); i < count; i++ {
		if len(b) < 5 {
			return nil, fmt.Errorf("short step %d", i)
		}
		tag, a := b[0], binary.BigEndian.Uint32(b[1:5])
		b = b[5:]
		var extra uint32
		if tag == format.Trans || tag == format.EqTrue {
			if len(b) < 4 {
				return nil, fmt.Errorf("missing operand at step %d", i)
			}
			extra = binary.BigEndian.Uint32(b)
			b = b[4:]
		}
		steps = append(steps, CertStep{Index: int(i), Tag: tagName(tag), Words: stepWords(tag, a, extra), A: a, B: extra})
	}
	return steps, nil
}

func tagName(tag byte) string {
	switch tag {
	case format.Assume:
		return "assume"
	case format.Refl:
		return "refl"
	case format.Symm:
		return "symm"
	case format.Trans:
		return "trans"
	case format.DoubleNot:
		return "doubleNot"
	case format.Cancel:
		return "cancel"
	case format.EqTrue:
		return "eqTrue"
	default:
		return fmt.Sprintf("tag-%d", tag)
	}
}

func stepWords(tag byte, a, b uint32) string {
	switch tag {
	case format.Assume:
		return fmt.Sprintf("Take assumption %d as true.", a)
	case format.Refl:
		return fmt.Sprintf("Node %d equals itself.", a)
	case format.Symm:
		return fmt.Sprintf("Reverse the equality from step %d.", a)
	case format.Trans:
		return fmt.Sprintf("Join the equalities from steps %d and %d.", a, b)
	case format.DoubleNot:
		return fmt.Sprintf("Cancel a double negation at node %d.", a)
	case format.Cancel:
		return fmt.Sprintf("Cancel the matching add and subtract at node %d.", a)
	case format.EqTrue:
		return fmt.Sprintf("The equality at node %d holds because of step %d.", a, b)
	default:
		return fmt.Sprintf("Unknown rule %d.", tag)
	}
}
