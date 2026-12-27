# Contracts and proofs in Lean

Use this only for what a Go rule cannot say, such as a rule about every sequence of calls, or for an important rule that `vergo verify` cannot prove by itself. Try a Go rule first.

Each target in `vergo.yaml` has two files:

- **`contract` says what must be true. The person owns it.** Explain it to them in plain words before you start on the proof, because they may not read Lean. Do not change it afterwards without asking.
- **`proof` shows that the code meets it. You own it.** Write it as you like. Nobody has to read it, because Lean checks it.

## Steps

1. `vergo init` creates `vergo.yaml` if there is none.
2. `vergo add ./pkg:Func --name ID` starts a contract and a proof.
3. `vergo explain ID` shows the inputs, the result and what has to be proved. For a method, name the type, as in `./pkg:Quota.Take`.
4. Write the contract and have the person confirm it.
5. Edit the proof and run `vergo verify ID` until it passes. An error shows the goal that is left. Change the proof, not the contract.

Vergo rejects proofs that use `sorry`, `native_decide` or new axioms.

`vergo status` says whether earlier results still belong to the current code. After a change to the code, run `vergo verify` again and repair the proof.

Pass on every warning. `rule_ignores_code` and `rule_always_true` mean that the contract says nothing about the code.

More: [Lean contracts and proofs](https://github.com/nickethier/vergo/blob/main/docs/modules.md)
