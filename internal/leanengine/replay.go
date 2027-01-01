package leanengine

import (
	"context"
	"crypto/sha256"
	"errors"
	"fmt"

	"github.com/nickethier/vergo/internal/certificate"
	certfmt "github.com/nickethier/vergo/internal/certificate/format"
	"github.com/nickethier/vergo/internal/engine"
	"github.com/nickethier/vergo/internal/logic"
	"github.com/nickethier/vergo/internal/proofpath"
)

// ReplayCheck binds two checks of one derivation. A plain Check from
// independent search cannot substitute for replay of the certificate.
type ReplayCheck struct {
	Native certificate.Result
	Lean   Check
}

// replayStep records the exact encoded operands and the fact reconstructed
// independently of the native checker. Holds uses Left alone. Otherwise
// the fact is Equal(Left, Right). All expression indices address the goal.
type replayStep struct {
	Tag         byte
	A, B        uint32
	Holds       bool
	Left, Right uint32
}

var ErrReplay = errors.New("invalid certificate replay")

// Replay requires the caller's independently retained certificate digest.
// Recheck both paths on the same bytes, within the remaining deadline.
// Neither the original proof script nor a producer-supplied theorem is used.
func (a *Adapter) Replay(ctx context.Context, r engine.Request, wire []byte, expected [32]byte) (ReplayCheck, error) {
	ctx, cancel := context.WithTimeout(ctx, r.Budget)
	defer cancel()
	if err := r.Validate(engine.Lean); err != nil {
		return ReplayCheck{}, err
	}
	if err := r.Validate(engine.Native); err != nil {
		return ReplayCheck{}, err
	}
	if err := ctx.Err(); err != nil {
		return ReplayCheck{}, err
	}
	if len(wire) > certfmt.MaxBytes {
		return ReplayCheck{}, logic.ErrLimit
	}
	if sha256.Sum256(wire) != expected {
		return ReplayCheck{}, fmt.Errorf("%w: certificate digest mismatch", ErrReplay)
	}
	artifact, err := replayArtifact(ctx, r.Goal, wire)
	if err != nil {
		return ReplayCheck{}, err
	}
	native, err := certificate.Check(ctx, r.Goal, wire)
	if err != nil {
		return ReplayCheck{}, err
	}
	if native.ArtifactDigest != expected || native.ObligationID != r.Goal.ID() {
		return ReplayCheck{}, fmt.Errorf("%w: native binding", ErrReplay)
	}
	stats, err := a.exchange(ctx, r.ID, native.ObligationID, artifact)
	if err != nil {
		return ReplayCheck{}, fmt.Errorf("Lean replay: %w", err)
	}
	if err := ctx.Err(); err != nil {
		return ReplayCheck{}, err
	}
	return ReplayCheck{Native: native, Lean: Check{RequestID: r.ID, ObligationID: native.ObligationID, ArtifactDigest: sha256.Sum256([]byte(artifact)), Environment: a.env, LeanBuild: build, Policy: r.Policy, Stats: stats}}, nil
}

func replayArtifact(ctx context.Context, o *logic.Obligation, wire []byte) (string, error) {
	v, payload, err := proofpath.Unpack(o.ID(), wire)
	if err != nil {
		return "", fmt.Errorf("%w: %w", ErrReplay, err)
	}
	switch v {
	case proofpath.Branch:
		return renderBranch(ctx, o, payload)
	case proofpath.Bits:
		return "", proofpath.ErrUnsupported
	}
	steps, err := decodeReplay(ctx, o, wire)
	if err != nil {
		return "", err
	}
	return renderReplay(ctx, o, steps)
}
