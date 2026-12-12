# Go image geometry proofs

The point contract follows every finite sequence of `Point.Add`, `Point.Sub` and `Point.Mul` from a representable starting point. It computes a reference result with unbounded integers and reduces each coordinate to its signed Go `int` representative at the end of the trace. The actual result equals that reference and stays in the signed range. [Contract](Point.lean) · [Proof](PointProof.lean)

The rectangle contract checks every call in any finite sequence of `Rectangle.Canon`, `Rectangle.Intersect` and `Rectangle.Union`. Canon sorts the corners and is idempotent. Intersection contains exactly the points common to both operands and returns the zero rectangle when empty. Union returns a least covering rectangle under half-open point membership and follows Go's choice of return value when an operand is empty. Its well-formedness guarantee assumes both operands are well formed. [Contract](Rectangle.lean) · [Proof](RectangleProof.lean)

From the repository root, build the CLI for the host. Each check selects the Go standard-library build for the indicated target architecture. The same Lean files cover both word widths.

```sh
go build -o ./vergo ./cmd/vergo
for arch in amd64 386; do
  GOOS=linux GOARCH="$arch" ./vergo check -pkg image \
    -machine Point.Add,Point.Sub,Point.Mul \
    -contract examples/geometry/Point.lean -proof examples/geometry/PointProof.lean
  GOOS=linux GOARCH="$arch" ./vergo check -pkg image \
    -machine Rectangle.Canon,Rectangle.Intersect,Rectangle.Union \
    -contract examples/geometry/Rectangle.lean -proof examples/geometry/RectangleProof.lean
done
```
