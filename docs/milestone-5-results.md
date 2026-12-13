# Milestone 5 adoption results

[User guide](modules.md) · [Plan and exact scope](milestone-5.md) · [Public fixture](../testdata/module)

A fresh agent used the installed CLI and the module guide to write two contracts and four proofs in the existing Isopleth module. All eight checks passed on unchanged Go code. Removing one character from one implementation broke exactly the two expected checks. A rewrite preserving its behavior passed with all contract and proof bytes unchanged.

## What the result means

Each implementation of isNumberByte and isNumberTerminator in strictjson and evidence satisfies its shared alphabet contract for every byte, on linux/amd64 and linux/386. The proofs quantify over Nat with a bound and use Lean's ordinary `decide` on Fin 256. The contracts use independently stated disjunctions. Separate Lean projects bind the same proposition to different generated implementations.

This says nothing about accepting a whole JSON number, EOF handling, parser correctness, numerical simulation or the other 942 declarations. Translation agreement is conditional on the [existing trust boundary](consolidation.md). The receipt records evidence about the selected inputs. It provides no policy guarantee that a reviewer selected a useful proposition or kept all targets enabled.

## Reproduction and measurements

The private [Isopleth snapshot](https://github.com/nickethier/isopleth/tree/62e2501b9d5b79223fa346eb95a90d092421ea74) was reconstructed from GitHub after direct clone access failed. All 782 blobs matched the nontruncated Git tree, including modes and paths. Local Git reproduced tree `9dce853c39c18133c96d21488680ee9fc54a4050`. The adoption patch adds vergo.yaml, two contracts, four proofs and a receipt ignore rule. It changes no Go file or dependency. Keep the patch and reports in the private consumer environment.

The host used Go 1.26.12, Lean 4.22.0 and Linux amd64. Times below measure individual commands with overlapping test jobs. They include neither downloading toolchains nor agent reasoning. Treat them as observations from one trial.

| Step | Wall time | Result |
|---|---:|---|
| Clean local Vergo clone, go install with cached dependencies | 3.21 s | Standalone binary installed |
| Public fixture, first verify take | 2.53 s | One method proved. The fixture test also verifies both dispatch cases |
| Isopleth doctor | 0.12 s | Module and toolchains identified |
| Scan with empty Go build cache and dependencies present | 43.02 s | 22 packages, zero load errors |
| Agent's first scan with existing build cache | 14.14 s | Same inventory |
| Agent's first add | 3.45 s | Registered strictjson number classifier |
| Initial scaffold verification | 8.47 s | Nonzero exit with proof_error |
| First attempted two-width proof | 32.12 s | One pass, one input change detected |
| First matrix attempt | 86.29 s | Five current results, three invalidated by a contract edit |
| First fully successful frozen matrix | 72.72 s | Eight fresh proofs |
| Independent repeat with two Go scheduler threads | 41.71 s | Eight fresh proofs |

The agent changed a Lean definition to an abbreviation for decidability and sorted the delimiter list by ASCII value. Both edits overlapped verification jobs. The checker rejected affected results. Freeze files before starting the matrix and use one owner for each shared contract. A reviewer checked the sets and suggested checking the decision procedure. No reference proof, private mutation or Go rewrite was supplied to the author.

## Regression experiments

The independent reviewer compared each Go function against explicit decimal byte tables in temporary same-package tests. All 1,024 baseline classifications matched. The mutation produced one difference, uppercase E (69) in evidence. Lean's tactic failure and the concrete Go witness are separate observations.

The following replay used the final alphabet ordering, a fresh copy and the same four proofs throughout. No mutation touched the pilot checkout.

| Change | Expected and observed | Wall time |
|---|---|---:|
| Read fresh status | 8 current receipts | 2.57 s |
| Edit shared number contract, then status | Both packages on both widths stale, all four delimiter receipts current | 2.51 s |
| Restore contract, remove uppercase E only from evidence, then verify | 6 passed, 2 proof errors, nonzero exit | 37.25 s |
| Rewrite evidence with a switch and digit bounds, then verify | 8 passed, zero exit | 35.49 s |

## Discovery and next investments

The host scan inventoried 946 declarations. Signature screening left 16 probes across nine SSA packages. Five reached a rendered model, including the four pilot functions and artifact.jsonSpace. The latter remains outside the manifest. On the cold scan, the Vergo process allocated 915 MB cumulatively and held 466 MB of Go heap at completion. These figures exclude subprocesses and do not measure peak resident memory.

| First blocker | Declarations |
|---|---:|
| Receiver | 457 |
| Argument | 430 |
| Signature | 22 |
| Result | 20 |
| SSA operation | 9 |
| Conversion, type parameters, rendering | 1 each |

A blocker count measures the first reported obstacle. Many functions face further obstacles. Adding pointer support alone would therefore unlock fewer than the receiver count suggests.

1. Implement signed widening and range checks for ir.inRange and ir.validExponent. Anchor the design in both word sizes and reject truncating conversions until modeled.
2. Add candidate-only human output and group blockers by underlying type. Keep complete JSON and measure scan memory on larger modules.
3. Prototype read-only receiver projection separately from pointer mutation. Measure how many methods then reach a second blocker. Use ir.IsNameRune as a small independent signed-rune target.
4. Improve the agent loop with a compact proof diagnostic view, clearer change reasons and explicit contract review before parallel proof jobs. Keep CI fresh and the full evidence report available.
5. Select a separate protocol with real interleavings for a Quint trial. Keep solver floats, general strings, maps and aliasing outside the current guarantees.

## Baseline and regression checks

At the pinned revision the repository had no CI configuration or recorded GitHub checks. The prescribed vet and CLI build passed before and after adoption. The baseline Go 1.26.12 suite had 17 passing packages, four without tests and one failing package. TestProviderRegenerateRP5 compares gzip bytes for two evidence fixtures. Both decoded CSVs were identical to the checked-in data. Go 1.25.0 reproduced the compressed-byte difference. The pilot left the fixtures alone.

The post-adoption suite repeated that fixture failure. The evidence test process was killed under concurrent load and passed in isolation with two Go scheduler threads. Strictjson passed separately. The pilot does not establish a green Isopleth CI baseline.

The Vergo release checks include Go vet, module checksum verification, the public fixture, focused module tests with and without Lean available, and the existing Go and Lean suites. Historical replay reproduced all 24 original and 24 edited accepted proofs. The four deliberately weak fixed tactics still failed as expected.
