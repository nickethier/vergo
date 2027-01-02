package certificate

import (
	"context"
	"crypto/sha256"
	"errors"
	"fmt"

	"github.com/nickethier/vergo/experiments/tour/artifact/bitproof"
	"github.com/nickethier/vergo/experiments/tour/artifact/branch"
	"github.com/nickethier/vergo/experiments/tour/artifact/logic"
	"github.com/nickethier/vergo/experiments/tour/artifact/proofpath"
)

func checkAdditional(ctx context.Context, o *logic.Obligation, wire []byte, v uint32, payload []byte) (Result, error) {
	var verifier proofpath.Calculus
	switch v {
	case proofpath.Branch:
		verifier = branch.Calculus{}
	case proofpath.Bits:
		verifier = bitproof.Calculus{}
	default:
		return Result{}, ErrInvalid
	}
	if err := verifier.Check(ctx, o, payload); err != nil {
		if ctx.Err() != nil {
			return Result{}, ctx.Err()
		}
		if errors.Is(err, logic.ErrLimit) {
			return Result{}, err
		}
		return Result{}, fmt.Errorf("%w: %w", ErrInvalid, err)
	}
	if err := ctx.Err(); err != nil {
		return Result{}, err
	}
	return Result{ObligationID: o.ID(), ArtifactDigest: sha256.Sum256(wire)}, nil
}
