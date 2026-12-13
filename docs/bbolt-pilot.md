# bbolt adoption trial

We ran the baseline (16033a1) and Milestone 6 Vergo binaries against [nickethier/bbolt dd14c15](https://github.com/nickethier/bbolt/tree/dd14c152b0da15b6d1568e146295dfdd57906cff). Go 1.26.12 loaded all 14 packages on linux/amd64 and linux/386. Neither trial changed the library implementation.

## What was reachable

Both versions found exactly one candidate among 561 declarations per platform. The remaining 560 first blockers with Milestone 6 were 364 receivers, 132 arguments, 42 results, 21 unsupported signatures and one unselectable declaration. Two argument blockers moved to result blockers. Of 232 declarations in the root package, 188 stopped at the receiver check. There were no candidates in the public root API or internal/freelist.

The one candidate was [common.NewInBucket](https://github.com/nickethier/bbolt/blob/dd14c152b0da15b6d1568e146295dfdd57906cff/internal/common/bucket.go). The constructor initializes a bucket header, including the inline root sentinel. The pilot used the module workflow with a two-platform manifest and this contract.

```lean
import Model

def Contract : Prop :=
  ∀ root seq : BitVec 64,
    (implementation root seq).f_root = root ∧
    (implementation root seq).f_sequence = seq
```

Both proofs passed. A first proof by reflexivity broke when the sequence field was initialized with `seq | 0`. Using `intro root seq` and `simp [implementation]` proved both versions unchanged. Clearing the sequence instead failed both proofs. Native tests covered three roots and four sequence values, including both unsigned maxima, and distinguished the regression at (0, 1). This establishes preservation of field values in the generated constructor model. It says nothing about serialization layout, database recovery, or subsequent sequence updates.

## A stronger next test

[Page.IsValidPage](https://github.com/nickethier/bbolt/blob/dd14c152b0da15b6d1568e146295dfdd57906cff/internal/common/page.go) recognizes exactly 0x01, 0x02, 0x04 and 0x10. The pilot checked all 65,536 flag values natively on both widths with page ID 3, count 0 and overflow 0. Changing the branch check from equality to bit membership admitted 0x03 and failed both tests. The internal/common package tests passed with the original code. **This is a native test only.** Vergo cannot yet lower this method.

For the next trial, add uint16 across the entire pipeline and restrict pointer support to a non-nil, read-only receiver on a flat record. Require evidence of the non-nil domain and reject mutation, escapes, pointer identity, unsafe operations and unmodeled calls. Start with the two InBucket getters, then prove the four page classifiers and their composition. Quantify over all header fields and preserve the 0x03 counterexample. A nil receiver must either have an explicit modeled panic or fall outside a documented and checked domain. Rerun the pinned scans after each change.

Use bbolt to measure progress on real method bodies and keep Isopleth for signed-predicate regressions. Tracking both prevents improvements to one workload from masking the limits of the other.
