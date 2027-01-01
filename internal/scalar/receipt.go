// Package scalar is the opt-in scalar policy boundary. It always performs
// fresh checks. An old receipt is only a comparison target.
package scalar

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"runtime"

	"github.com/nickethier/vergo/internal/engine"
	"github.com/nickethier/vergo/internal/evidence"
	"github.com/nickethier/vergo/internal/incremental"
	"github.com/nickethier/vergo/internal/logic"
)

type Receipt struct {
	Schema, Checker, Toolchain, Target, Inputs, Pattern, Filter, Plan string
	Policy                                                            engine.Policy
	Roots                                                             []string
	Claims                                                            []Claim
}
type Claim struct {
	ID      string
	Origins []logic.Origin
	Checks  []Check
}
type Check struct {
	Kind, NativeBuild, NativeArtifact, LeanBuild, Environment, LeanArtifact, Audit string
}
type Result struct {
	Decision       string
	Receipt        *Receipt `json:",omitempty"`
	Diagnostics    []string `json:",omitempty"`
	Reused         int
	AnalysisReused bool
}

// Verify accepts one package pattern. Callers must hold sources, contracts
// and tool installations stable. Hash the selected test graph on both sides
// of verification, including any requested witness execution.
func Verify(ctx context.Context, s incremental.Selection, opts incremental.Options, confirm bool) (Result, error) {
	var out Result
	if len(s.Patterns) != 1 || s.Patterns[0] == "" {
		return out, errors.New("select one package pattern")
	}
	if err := ctx.Err(); err != nil {
		return out, err
	}
	r, before, err := incremental.VerifySnapshot(ctx, s, opts)
	out.AnalysisReused = r.AnalysisReused
	if err != nil {
		return Result{Decision: string(r.Decision)}, err
	}
	out.Decision = string(r.Decision)
	rec := Receipt{Schema: "vergo.scalar/v1", Toolchain: before.GoVersion, Target: before.GOOS + "/" + before.GOARCH, Inputs: before.Digest, Pattern: s.Patterns[0], Policy: r.Policy}
	if s.Run != nil {
		rec.Filter = s.Run.String()
	}
	manifest, err := json.Marshal(r.Manifest)
	if err != nil {
		return Result{}, err
	}
	rec.Plan = fmt.Sprintf("%x", sha256.Sum256(manifest))
	for _, root := range r.Roots {
		rec.Roots = append(rec.Roots, fmt.Sprintf("%x", root.Claim.ID()))
	}
	for _, claim := range r.Claims {
		row := Claim{ID: fmt.Sprintf("%x", claim.ID), Origins: claim.Origins}
		for _, e := range claim.Evidence {
			if e.Reused {
				out.Reused++
			}
			if e.Status != engine.Candidate {
				reason := fmt.Sprintf("%s %s: %s", row.ID, e.Status, e.Reason)
				if e.Witness != nil {
					reason += fmt.Sprintf(" model inputs %v", e.Witness.Inputs)
					if confirm {
						program, err := reproduce(ctx, s, r, claim.ID, e.Witness.Inputs)
						if err != nil {
							return Result{}, err
						}
						if program != "" {
							out.Decision = "refuted"
							reason += " confirmed in Go: " + program
						}
					}
				}
				out.Diagnostics = append(out.Diagnostics, reason)
				continue
			}
			c := Check{NativeBuild: e.NativeBuild}
			n, l := e.Native, e.Lean
			switch {
			case e.Replay != nil:
				c.Kind = "replay"
				n, l = &e.Replay.Native, &e.Replay.Lean
			case n != nil:
				c.Kind = "native"
			case l != nil:
				c.Kind = "lean"
			default:
				return Result{}, errors.New("missing checked evidence")
			}
			if n != nil {
				c.NativeArtifact = fmt.Sprintf("%x", n.ArtifactDigest)
			}
			if l != nil {
				c.LeanBuild, c.Audit = l.LeanBuild, l.Stats.Audit
				c.Environment = fmt.Sprintf("%x", l.Environment)
				c.LeanArtifact = fmt.Sprintf("%x", l.ArtifactDigest)
			}
			row.Checks = append(row.Checks, c)
		}
		rec.Claims = append(rec.Claims, row)
	}
	if confirm && len(out.Diagnostics) > 0 {
		after, err := evidence.CollectTest(s.Dir, s.Patterns[0], false)
		if err != nil {
			return Result{}, err
		}
		if before.Digest != after.Digest {
			return Result{}, errors.New("source inputs changed during verification")
		}
	}
	if r.Decision == incremental.Checked {
		path, err := os.Executable()
		if err != nil {
			return Result{}, err
		}
		f, err := os.Open(path)
		if err != nil {
			return Result{}, err
		}
		defer f.Close()
		h := sha256.New()
		if _, err := io.Copy(h, f); err != nil {
			return Result{}, err
		}
		rec.Checker = fmt.Sprintf("%s/%x", runtime.Version(), h.Sum(nil))
		out.Receipt = &rec
	}
	if err := ctx.Err(); err != nil {
		return Result{}, err
	}
	return out, nil
}

// Compare checks exact canonical bytes after a fresh successful run. A
// changed file, unknown field or duplicate JSON key cannot earn credit.
func (r Result) Compare(in io.Reader) error {
	b, err := r.Bytes()
	if err != nil {
		return err
	}
	prior, err := io.ReadAll(io.LimitReader(in, int64(len(b))+1))
	if err != nil {
		return err
	}
	if !bytes.Equal(prior, b) {
		return errors.New("stale or invalid scalar receipt")
	}
	return nil
}
func (r Result) Bytes() ([]byte, error) {
	if r.Receipt == nil || r.Decision != "checked" {
		return nil, errors.New("no checked scalar receipt")
	}
	return json.MarshalIndent(r.Receipt, "", "  ")
}
