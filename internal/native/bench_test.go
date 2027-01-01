package native

import (
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/certificate"
	"github.com/nickethier/vergo/internal/condition"
	"github.com/nickethier/vergo/internal/engine"
	"github.com/nickethier/vergo/internal/logic"
)

func BenchmarkNative(b *testing.B) {
	p, err := condition.Generate(scalar, nil, nil, ".")
	if err != nil {
		b.Fatal(err)
	}
	if err := p.Validate(scalar, nil, nil, "."); err != nil {
		b.Fatal(err)
	}
	for _, root := range p.Roots() {
		id := root.Origin.Program
		benchmark(b, request(id[strings.LastIndexByte(id, '.')+1:], root.Claim))
	}
	// True but outside the reduction rules: x + 0 == x.
	o := goal(b, logic.Spec{Width: 64, Inputs: []logic.Sort{logic.BV8}, Nodes: []logic.Node{
		{Op: logic.Arg, Sort: logic.BV8},
		{Op: logic.Const, Sort: logic.BV8},
		{Op: logic.Add, Sort: logic.BV8, Args: []uint32{0, 1}},
		{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{2, 0}},
	}, Conclusion: 3})
	benchmark(b, request("AddZero", o))
}

func benchmark(b *testing.B, r engine.Request) {
	ctx := b.Context()
	a, err := engine.Execute(ctx, r, engine.Native, Runner{})
	if err != nil || a.Status == engine.Error {
		b.Fatal(a, err)
	}
	name := r.ID + "/" + string(a.Status)
	b.Run(name+"/search", func(b *testing.B) {
		for b.Loop() {
			if got := search(ctx, r); got.Status != a.Status {
				b.Fatal(got)
			}
		}
	})
	if a.Status == engine.Candidate {
		b.Run(name+"/check", func(b *testing.B) {
			for b.Loop() {
				if _, err := certificate.Check(ctx, r.Goal, a.Artifact.Bytes); err != nil {
					b.Fatal(err)
				}
			}
			b.ReportMetric(float64(len(a.Artifact.Bytes)), "bytes/cert")
		})
	}
	b.Run(name+"/wall", func(b *testing.B) {
		for b.Loop() {
			got, err := engine.Execute(ctx, r, engine.Native, Runner{})
			if err != nil || got.Status != a.Status {
				b.Fatal(got, err)
			}
		}
	})
}
