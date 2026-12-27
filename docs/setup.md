# Set up Vergo

You need Vergo v0.2.0 or newer. `vergo version` shows yours, and `go install github.com/nickethier/vergo/cmd/vergo@latest` gets the newest release.

`vergo setup` prepares a Go module, and your machine, for proving rules. Run it inside the module.

```sh
vergo setup
```

By default it does three things. It lists both first, with the size and location of the download, and changes nothing until you answer yes.

1. **Installs Lean 4.22.0**, the version Vergo uses to prove rules. `vergo demo`, `vergo scan`, `vergo rules` and `vergo try` work without it.
2. **Builds Vergo's proof library** with Lean, so that your first proof does not have to wait for it. This takes a minute or two.
3. **Writes a guide for coding agents** into the module.

With `-quint` it also installs [Quint](#the-quint-install), for [testing a Go service against a model](distributed.md). To install only Quint, in any directory, run:

```sh
vergo setup -quint -lean=false -guide=false
```

| Option | Effect |
| --- | --- |
| `-yes` | Does not ask. Without it, setup changes nothing when it cannot ask, for example in CI or with `--json`. |
| `-quint` | Also installs Quint 0.35.0. |
| `-guide=false` | Leaves out the guide. Use this in CI. |
| `-lean=false` | Leaves out Lean and the proof library. |
| `-library=false` | Leaves out the proof library. The first proof that needs it builds it. Use this in CI. |

Running it again is safe. It does only what is still missing.

## The Lean install

| Platform | Download | On disk |
| --- | --- | --- |
| Linux amd64 | 394 MB | 2.0 GB |
| Linux arm64 | 393 MB | 2.0 GB |
| macOS amd64 | 387 MB | 1.9 GB |
| macOS arm64 | 381 MB | 1.9 GB |

- **Location.** Lean goes to `.vergo/lean-4.22.0` in your home directory. Set `VERGO_HOME` to an absolute path to use another directory, and keep it set when you run Vergo. To uninstall, delete the directory. The install needs room for the download as well while it runs.
- **Proof library.** Lean compiles the libraries that `vergo verify` uses for its proofs once for each version of Vergo. Setup builds the ones that rules with loops need. If you skip that or update Vergo, the next run of `vergo verify` builds them, which takes a minute or two and shows how far it is. A few rules need more, such as those about `strings.ToLower` or floating-point arithmetic, and the first one adds up to a minute. None of this counts towards the time limit of a rule. Vergo keeps them in `vergo/lean` in your user cache directory, such as `~/.cache` on Linux or `~/Library/Caches` on macOS. You can delete them at any time. Whoever can write to that directory, or to the one that Lean is in, can make Vergo accept a wrong proof, so don't share either with people you don't trust.
- **Your own Lean stays as it is.** Setup does not touch elan, its toolchains or your `PATH`. Only Vergo uses the new Lean, and it prefers that one to a `lean` on `PATH`. If Lean 4.22.0 already works, through elan or otherwise, setup uses it and downloads nothing.
- **Integrity.** The archive comes from the [official Lean release](https://github.com/leanprover/lean4/releases/tag/v4.22.0). Its size and SHA-256 are fixed in [Vergo's source](../internal/lean/install.go), and Vergo refuses anything else before unpacking it. A failed or cancelled install leaves nothing behind.

On other platforms, install Lean 4.22.0 yourself and put it on `PATH`.

## The Quint install

Only `vergo setup -quint` installs Quint. It needs neither Node nor npm. The option needs Vergo v0.3.0 or newer.

| Platform | Download | On disk |
| --- | --- | --- |
| Linux amd64 | 136 MB | 137 MB |
| Linux arm64 | 137 MB | 138 MB |
| macOS amd64 | 112 MB | 113 MB |
| macOS arm64 | 100 MB | 101 MB |

- **Location.** Quint goes to `.vergo/quint-0.35.0` in your home directory, or below `VERGO_HOME`. The directory holds the Quint command and its evaluator, which runs simulations. To uninstall, delete the directory.
- **Your own Quint stays as it is.** Setup does not touch `PATH`, `~/.quint` or `QUINT_HOME`. Vergo looks at `VERGO_QUINT_BIN` first, then for a `quint` on `PATH`, and then for its own copy. If one of the first two is Quint 0.35, setup uses it and downloads nothing.
- **Another version on `PATH`.** Vergo does not silently skip it. It reports the version and stops. Setup still installs its own copy and prints the `VERGO_QUINT_BIN` setting that selects it.
- **Integrity.** Both files come from the [official Quint releases](https://github.com/quint-co/quint/releases/tag/v0.35.0). Their sizes and SHA-256 are fixed in [Vergo's source](../internal/quint/release/release.go), and Vergo refuses anything else before running it. A failed or cancelled install leaves nothing behind.
- **Java.** Simulation and tests of Go code do not need Java. The bounded check (`mode: bmc` or `both`) and `vergo temporal` need Java 21. The first bounded check also makes Quint download its model checker, Apalache. Vergo's own copy keeps it in the same directory.

On other platforms, install Node and run `npm install -g @informalsystems/quint@0.35.0`.

## The guide for coding agents

Setup creates `VERGO.md` in the module root. It tells an agent which commands to run, what each result means, and who owns what: **you own the rules, the agent owns the proof, and a rule is never weakened to make it pass.** Commit it with your code.

Agents find it through the instruction files they already read:

- If you have an `AGENTS.md`, a `CLAUDE.md` or a `.claude/CLAUDE.md`, setup adds a short section to the end of it. It never changes or removes your text, and adds nothing to a file that already mentions `VERGO.md`.
- If you have none of these, it creates a short `AGENTS.md`.
- If you have changed `VERGO.md`, setup leaves it alone. To get the guide for a newer Vergo, delete the file and run setup again.

The guide is an instruction, not a lock. Review changes to rules in a pull request as you would review changes to tests.

## For maintainers: changing the Lean version

Update the version, sizes and digests in [`internal/lean`](../internal/lean). GitHub publishes its own digest for each archive. Compare them with the ones in the source:

```sh
gh api repos/leanprover/lean4/releases/tags/v4.22.0 --jq '.assets[] | [.name, .size, .digest] | @tsv'
```

## For maintainers: changing the Quint version

Update the versions in [`internal/quint/bundle.go`](../internal/quint/bundle.go) and the sizes and digests in [`internal/quint/release`](../internal/quint/release/release.go). The evaluator version must be the one that the Quint release asks for, `QUINT_EVALUATOR_VERSION` in its source. Compare the digests with GitHub's:

```sh
gh api repos/quint-co/quint/releases/tags/v0.35.0 --jq '.assets[] | [.name, .size, .digest] | @tsv'
gh api repos/quint-co/quint/releases/tags/evaluator/v0.8.0 --jq '.assets[] | [.name, .size, .digest] | @tsv'
```
