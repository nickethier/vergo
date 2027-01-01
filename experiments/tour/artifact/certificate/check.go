// Package certificate checks one native derivation against an independently
// validated logical obligation. It never searches for a proof.
package certificate

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/binary"
	"errors"
	"fmt"

	"github.com/nickethier/vergo/experiments/tour/artifact/certificate/format"
	"github.com/nickethier/vergo/experiments/tour/artifact/logic"
	"github.com/nickethier/vergo/experiments/tour/artifact/proofpath"
)

var ErrInvalid = errors.New("invalid native certificate")

// Result binds a successful derivation to its goal and exact artifact.
// It does not discharge dependencies or authorize a source-level receipt.
type Result struct {
	ObligationID   logic.ID
	ArtifactDigest [sha256.Size]byte
}

// Check returns a zero Result on failure. Errors matching logic.ErrLimit or
// ctx.Err() leave checking unresolved. Bad evidence matches ErrInvalid.
func Check(ctx context.Context, expected *logic.Obligation, wire []byte) (Result, error) {
	if err := ctx.Err(); err != nil {
		return Result{}, err
	}
	if len(wire) > format.MaxBytes {
		return Result{}, logic.ErrLimit
	}
	if expected == nil || len(expected.Bytes()) == 0 {
		return Result{}, ErrInvalid
	}
	v, payload, err := proofpath.Unpack(expected.ID(), wire)
	if err != nil {
		return Result{}, fmt.Errorf("%w: %w", ErrInvalid, err)
	}
	if v != 0 {
		return checkAdditional(ctx, expected, wire, v, payload)
	}
	body, ok := bytes.CutPrefix(wire, []byte(format.Domain))
	if !ok || len(wire) < format.HeaderSize {
		return Result{}, fmt.Errorf("%w: bad header", ErrInvalid)
	}
	version := binary.BigEndian.Uint32(body)
	if version != format.Version && version != format.ExtendedVersion {
		return Result{}, fmt.Errorf("%w: unknown version", ErrInvalid)
	}
	extended := false
	id := logic.ID(body[4:36])
	if expected == nil || id != expected.ID() {
		return Result{}, fmt.Errorf("%w: obligation mismatch", ErrInvalid)
	}
	count := binary.BigEndian.Uint32(body[36:40])
	body = body[40:]
	if count > format.MaxSteps {
		return Result{}, logic.ErrLimit
	}
	if count == 0 || len(body) < int(count)*5 || len(body) > int(count)*9 {
		return Result{}, fmt.Errorf("%w: inconsistent step count", ErrInvalid)
	}

	s := expected.Spec()
	if len(s.Nodes) == 0 {
		return Result{}, fmt.Errorf("%w: uninitialized obligation", ErrInvalid)
	}
	facts := make([]fact, count)
	for i := range facts {
		if err := ctx.Err(); err != nil {
			return Result{}, err
		}
		if len(body) < 5 {
			return Result{}, fmt.Errorf("%w: short step %d", ErrInvalid, i)
		}
		tag, a := body[0], binary.BigEndian.Uint32(body[1:5])
		body = body[5:]
		var b uint32
		if tag >= format.Identity {
			if version != format.ExtendedVersion {
				return Result{}, fmt.Errorf("%w: extension in v1", ErrInvalid)
			}
			extended = true
		}
		if tag == format.Trans || tag == format.EqTrue || tag == format.Fold || tag == format.Congr {
			if len(body) < 4 {
				return Result{}, fmt.Errorf("%w: missing operand at step %d", ErrInvalid, i)
			}
			b = binary.BigEndian.Uint32(body)
			body = body[4:]
		}
		f, ok := derive(s, facts[:i], tag, a, b)
		if !ok {
			return Result{}, fmt.Errorf("%w: rule %d at step %d", ErrInvalid, tag, i)
		}
		facts[i] = f
	}
	if !extended && version == format.ExtendedVersion {
		return Result{}, fmt.Errorf("%w: noncanonical version", ErrInvalid)
	}
	if len(body) != 0 {
		return Result{}, fmt.Errorf("%w: trailing data", ErrInvalid)
	}
	if facts[count-1] != holds(s.Conclusion) {
		return Result{}, fmt.Errorf("%w: wrong final fact", ErrInvalid)
	}
	// Edges point strictly backwards. Every nonfinal step must have a
	// later user, so following users must eventually reach the final step.
	for i, f := range facts[:count-1] {
		if err := ctx.Err(); err != nil {
			return Result{}, err
		}
		if !f.used {
			return Result{}, fmt.Errorf("%w: unused step %d", ErrInvalid, i)
		}
	}
	result := Result{ObligationID: id, ArtifactDigest: sha256.Sum256(wire)}
	if err := ctx.Err(); err != nil {
		return Result{}, err
	}
	return result, nil
}
