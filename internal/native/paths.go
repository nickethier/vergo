package native

import (
	"context"
	"errors"

	"github.com/nickethier/vergo/internal/bitproof"
	"github.com/nickethier/vergo/internal/branch"
	"github.com/nickethier/vergo/internal/engine"
	"github.com/nickethier/vergo/internal/proofpath"
)

// Order is part of search policy. Prefer a replayable certificate.
func additional(ctx context.Context, r engine.Request, previous engine.Attempt) engine.Attempt {
	for _, path := range []struct {
		version uint32
		solver  proofpath.Calculus
	}{
		{proofpath.Branch, branch.Calculus{}},
		{proofpath.Bits, bitproof.Calculus{}},
	} {
		if path.version == proofpath.Bits && r.Policy == engine.RequireReplay {
			continue
		}
		res, err := path.solver.Search(ctx, r.Goal)
		if errors.Is(err, proofpath.ErrUnsupported) {
			continue
		}
		if err != nil {
			return failure(r, err)
		}
		if res.Witness != nil {
			if res.Proof != nil {
				return failure(r, proofpath.ErrInvalid)
			}
			a := r.Reply(engine.Native, engine.Witness, "")
			a.Witness = &engine.Assignment{Inputs: res.Witness}
			return a
		}
		if res.Proof == nil {
			continue
		}
		wire, err := proofpath.Pack(path.version, r.Goal.ID(), res.Proof)
		if err != nil {
			return failure(r, err)
		}
		a := r.Reply(engine.Native, engine.Candidate, "")
		a.Artifact = &engine.Artifact{Format: Format, Bytes: wire}
		return a
	}
	return previous
}
