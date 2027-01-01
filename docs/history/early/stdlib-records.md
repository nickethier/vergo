# Standard-library records milestone
Historical, not current behavior.

**Goal.** Check two public CIDR operations against a common mathematical definition of matching high bits. Use the same extraction and proof machinery for an unrelated geometry package. The sorting work remains a separate milestone.

## Plan and results

| Stage | Compiler or proof work | Exit criterion | Result |
|---|---|---|---|
| 1 | Combine four netip word operations | All finite traces agree with a single 128-bit reference word | Included in the six-operation proof |
| 2 | Unsigned complement and borrow | Extend the trace with complement and decrement, including wraparound | [Uint128](../../../stdlib/net/netip/Uint128.lean) |
| 3 | Variable shifts and partial calls | Prove every bit of each mask and require panic on invalid lengths | [Mask generation](../../../stdlib/net/netip/Masks.lean), [clear](../../../stdlib/net/netip/MasksClear.lean), [set](../../../stdlib/net/netip/MasksSet.lean) |
| 4 | Nested records and local updates | Verify points and rectangles across finite histories | [Geometry](../../../stdlib/README.md) |
| 5 | Address identity and 32-bit narrowing | Verify successor and predecessor on packed addresses with zones | [Address traces](../../../stdlib/net/netip/Addr.lean) |
| 6 | Error nilness and shared CIDR lemmas | Show membership and existence of a common address for overlapping networks | [Contains](../../../stdlib/net/netip/Contains.lean), [Overlaps](../../../stdlib/net/netip/Overlaps.lean) |

Nine Lean contract/proof pairs cover nineteen selected standard-library entry points. Four pairs use `-machine` to check arbitrary finite histories. The other five check functions with individual inputs and explicit outcomes. The tests load Go source from the selected GOROOT, including unexported methods. No copy of the algorithm is substituted for the Go source.

## What the two CIDR proofs establish

[CIDR.lean](../../../internal/contracts/CIDR.lean) defines equality of the most significant bits. Its intersection theorem proves that two such constraints have a common witness precisely when the two addresses agree through the shorter length. Its mask theorem relates that predicate to the executable mask calculation. Both proofs import this module.

- **Contains.** For a well-formed representation, the extracted method finishes without panic. It returns true exactly for an unzoned address in the same family whose network bits match. The IPv4 proof uses the low 32 bits. The IPv6 proof uses all 128 bits. Invalid prefixes, invalid addresses, family mismatches and zoned queries return false.
- **Overlaps.** For two well-formed representations, the method finishes without panic. It returns true exactly when both prefixes are valid, belong to the same family and some address satisfies both network constraints. IPv4 witnesses use the mapped 96-bit prefix. The argument covers host bits left set, identical prefixes, zero-length networks, invalid prefixes and different families.

For example, `192.0.2.254/24` overlaps `192.0.2.1/25` even though the first address is outside the second network. An IPv4-mapped IPv6 query such as `::ffff:192.0.2.1` remains in the IPv6 family. Its low bits alone cannot make it a member of the IPv4 network.

## What is assumed

Vergo checks the extracted model against its quoted IR and the supplied proposition. The source loader, SSA translation, the abstractions here and the connection to compiled Go remain trusted. Tests exercise that boundary independently. The Lean audit checks transitive axioms. The contracts do not establish the behavior of parsing, allocation, the Go runtime or every method in these packages.

- Representable nonzero prefix tags have lengths in 0–32 or 0–128 as appropriate. The stored prefix address has no zone. IPv4 addresses use their mapped representation. The contracts spell out the exact predicates. They allow a zero length **tag** for invalid prefixes. The valid prefix **length** zero has tag one.
- [Zone identity](../../../internal/core/zone.go) models the specific `unique.Handle[net/netip.addrDetail]` by equality tokens. The model assumes stable, distinct values for the zero handle, IPv4 and unzoned IPv6. Other zone identities receive distinct tokens. Only the three reviewed globals may be loaded. A digest of Go 1.26.12's `netip.go` gates those reads. Review the declarations and rerun both targets when updating the digest. Interning itself is outside the proof.
- [Error projection](../../../internal/core/error_flag.go) retains only whether an error result is non-nil. It assumes `errors.New` returns a non-nil error and discarded `strconv.Itoa` calls and concatenations are total. The loader follows every use through string concatenations before discarding message construction. It is a Lean `Bool` in every profile, and [Milestone 45](../milestones/milestone-45.md) lists the supported uses. A string also returned or measured with `len` keeps its ordinary byte semantics. Checks on message operands still run in SSA order. Comparisons between arbitrary errors, inspection of text and dynamic method calls remain unsupported. The CLI exposes relevant assumptions under `model_assumptions`.
- The [partial result](../../../internal/core/Panic.lean) distinguishes a normal return from panic. Checks run in SSA order, even if an expression result is discarded. A negative signed shift count panics. An unsigned word shifted by its width or more yields zero. An arithmetic right shift of a signed value retains its sign. Partial transitions cannot silently enter the total `-machine` interface.

## Reproduce and review

Use Go 1.26.12 and Lean 4.22.0. From the repository root run

```sh
go test -count=1 -v ./cmd/vergo -run '^TestStdlibRecordProofs$'
go test -count=1 ./internal/core -run 'Test(Netip|OpaqueBoundaries|ImageRectangle|MachineWordShifts|RejectInvalidNested)'
sh scripts/verify.sh
python3 -B research/m3/replay.py
```

The [CLI matrix](../../../cmd/vergo/stdlib_records_test.go) checks the selected package, target width, agreement and audit for every pair on linux/386 and linux/amd64. The [native comparisons](../../../internal/core/netip_test.go) encode Go values through public methods. For each target they compare 30 successor and predecessor calls, 195 calls to `Addr.Prefix`, 255 membership checks and 289 overlap checks. Both targets use a host-native Go oracle. The 386 check selects its Go sources and ABI for extraction without executing a separate 386 binary.

The [proofs about Go's own library](../../../stdlib/README.md) include these. That page has the commands to check them.
