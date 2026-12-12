# CIDR and 128-bit arithmetic

Build the CLI for the host from the repository root. Select the target architecture when invoking the CLI. The examples extract the installed `net/netip` package directly.

```sh
go build -o vergo ./cmd/vergo
for arch in amd64 386; do
  GOOS=linux GOARCH="$arch" ./vergo check -pkg net/netip -profile auto \
    -func Prefix.Overlaps -contract examples/netip/Overlaps.lean \
    -proof examples/netip/OverlapsProof.lean || exit 1
done
```

To run another row, use the selector below and replace the two filenames with its contract and proof. All rows support the auto profile.

| Selector | Contract | Proof |
|---|---|---|
| `-machine uint128.and,uint128.or,uint128.xor,uint128.addOne,uint128.not,uint128.subOne` | [128-bit word](Uint128.lean) | [Trace](Uint128Proof.lean) |
| `-func mask6` | [High-bit mask](Masks.lean) | [Bits and panic](MasksProof.lean) |
| `-func uint128.bitsClearedFrom` | [Clear suffix](MasksClear.lean) | [Bits and panic](MasksClearProof.lean) |
| `-func uint128.bitsSetFrom` | [Set suffix](MasksSet.lean) | [Bits and panic](MasksSetProof.lean) |
| `-machine Addr.Next,Addr.Prev` | [Address arithmetic](Addr.lean) | [Trace](AddrProof.lean) |
| `-func Prefix.Contains` | [Membership](Contains.lean) | [High-bit equality](ContainsProof.lean) |
| `-func Prefix.Overlaps` | [Intersection](Overlaps.lean) | [Common address](OverlapsProof.lean) |

Use `obligations` without `-proof` to inspect the source-linked sites, assumptions and modules. Use `emit` with both files to produce standalone Lean. The [milestone report](../../docs/stdlib-records.md) explains the representation assumptions, toolchain pins and native comparisons.
