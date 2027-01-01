# Unreleased

`vergo demo` and `vergo init-quint` are gone. The same examples now live in
the repository.

- The refund rule is in [`examples/rules/refund`](../../examples/rules/refund).
  From that folder, `vergo verify ./...` proves the fixed function. The README
  shows the wrapping version and the input that breaks it.
- The deadline starter is in [`examples/models/deadline`](../../examples/models/deadline).
  From that folder, `vergo verify` finds the missed poll. The README shows the
  fix.

[`examples/README.md`](../../examples/README.md) lists the rest of the corpus.
