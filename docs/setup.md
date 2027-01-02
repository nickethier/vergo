# Set up Vergo

You need Vergo v0.2.0 or newer. `vergo version` shows yours, and `go install github.com/nickethier/vergo/cmd/vergo@latest` gets the newest release.

`vergo setup` prepares a Go module, and your machine, for proving rules. Run it inside the module.

```sh
vergo setup
```

By default it does three things. It lists the planned changes first, with the size and location of the download, and changes nothing until you answer yes.

1. **Installs Lean 4.22.0**, the version Vergo uses to prove rules. `vergo scan`, `vergo rules` and `vergo try` work without it.
2. **Builds Vergo's proof library** with Lean for common loops and the rules it can identify in this module. Other parts build when needed.
3. **Writes a skill for coding agents** into the module.

In CI, run `vergo setup -yes -guide=false` inside each module after checking out its rules. Use the same build settings and user cache for verification. Run setup again after changing rules. It reuses unchanged parts. New rule types, alternative proof attempts and packages that setup could not load can still require additional parts during verification.

Setup lists the selected module names. With `--json`, see `proof_library.modules` and, for a build, `proof_library.build_ns` (elapsed nanoseconds including cache lookups). Different variants may share a module name. Set `VERGO_LIBRARY_TRACE=1` for setup and verification to see the actual cache keys, hits, compilation times and save results on stderr. Keys depend on the Lean build, module name, source and compiled imports. Compilations can overlap, so their times do not add up to elapsed time. The per-rule Lean budget excludes library builds. Only reuse a cache you trust.

With `-quint` it also installs [Quint](#the-quint-install), for [testing a Go service against a model](quint-messages.md). To install only Quint, in any directory, run:

```sh
vergo setup -quint -lean=false -guide=false
```

| Option | Effect |
| --- | --- |
| `-yes` | Does not ask. Without it, setup changes nothing when it cannot ask, for example in CI or with `--json`. |
| `-quint` | Also installs Quint 0.35.0. |
| `-guide=false` | Leaves out the skill. Use this in CI. |
| `-lean=false` | Leaves out Lean and the proof library. It still writes the skill and the section in `AGENTS.md` or `CLAUDE.md`. |
| `-library=false` | Leaves out the proof library. `vergo verify` builds the parts it needs on demand. |
| `-all-libraries` | Build all Lean proof library variants, even outside a Go module. Requires Lean and library builds to be enabled. |

Running it again is safe. It does only what is still missing.

## The Lean install

| Platform | Download | On disk |
| --- | --- | --- |
| Linux amd64 | 394 MB | 2.0 GB |
| Linux arm64 | 393 MB | 2.0 GB |
| macOS amd64 | 387 MB | 1.9 GB |
| macOS arm64 | 381 MB | 1.9 GB |

- **Location.** Lean goes to `.vergo/lean-4.22.0` in your home directory. Set `VERGO_HOME` to an absolute path to use another directory, and keep it set when you run Vergo. To uninstall, delete the directory. The install needs room for the download as well while it runs.
- **Proof library.** Setup prepares common loop proofs and estimates what the rules already in this module need. Rules added later, rules in other modules, or different proof attempts may need more parts for text, sorting, floating point or other operations. Rerun `vergo setup -yes` after adding rules to update that selection. Verification can retry a failed default build.
- **Your own Lean stays as it is.** Setup does not touch elan, its toolchains or your `PATH`. Only Vergo uses the new Lean, and it prefers that one to a `lean` on `PATH`. If Lean 4.22.0 already works, through elan or otherwise, setup uses it and downloads nothing.
- **Integrity.** The archive comes from the [official Lean release](https://github.com/leanprover/lean4/releases/tag/v4.22.0). Its size and SHA-256 are fixed in [Vergo's source](../internal/lean/install.go), and Vergo refuses anything else before unpacking it. A failed or cancelled install leaves nothing behind.

On other platforms, install Lean 4.22.0 yourself and put it on `PATH`.

**On a Mac.** Proofs work on Apple silicon and on Intel. [A nightly run](testing-and-ci.md#macos) checks setup, the refund example and the rules benchmark on both. A pull request that changes the macOS workflow or the Lean install runs a smoke test of setup, the refund example and `vergo verify`. One kind of rule works on Intel only: if code multiplies floating-point numbers and also adds or subtracts them, as in `price - price*rate`, the rule is `blocked` on Apple silicon and other ARM processors. Go can round such a result once instead of twice there, and Vergo does not model that. Intel Macs are slower: on GitHub's, setup takes four to five minutes in total, and a rule that needs most of its time limit on Linux can need a longer `-timeout`. The archives of the [releases](https://github.com/nickethier/vergo/releases) are not signed by Apple, so macOS can refuse to open a `vergo` that you downloaded with a browser. Install with `go install` instead, or check the archive against `checksums.txt` and then run `xattr -d com.apple.quarantine vergo`.

## Preparing the proof library for CI

To move all library compilation out of the first verification, use the same Vergo binary, Lean installation and user cache for both commands.

```sh
vergo setup -yes -guide=false -all-libraries
vergo verify --json ./...
```

Allow about a GiB of extra cache space and time for a long initial build. On a four-CPU Linux runner, all 68 parts took about 35 minutes and 928 MiB. It fails if Vergo cannot read back every part. A second setup reuses matching parts. Each key includes the Lean build identity, module name, source and compiled imports. Different combinations of string and sorting operations can require different variants of the same module. Unchanged parts can survive a Vergo update.

Both commands accept `--json`. In the result, `proof_library.compile_ns` measures wall time in nanoseconds spent building missing parts, counting concurrent builds once. `cache_misses` lists their names, including repeated names for different variants, and is omitted on a warm run. Verification reports each rule's Lean time in `lean_ns` and rounded seconds in `lean_seconds`. Builds may overlap proofs and do not consume a rule's time limit.

Vergo keeps compiled parts under `vergo/lean` in the user cache directory, usually `~/.cache` on Linux or `~/Library/Caches` on macOS. Deleting them forces a rebuild. Anyone who can write there or to the Lean installation can make Vergo accept a wrong proof. Only restore caches from trusted writers.

## The Quint install

Only `vergo setup -quint` installs Quint. With it comes goint, which adds 3 MB to the download and 7 MB on disk. They need neither Node nor Java. The option needs Vergo v0.3.0 or newer.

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
- **goint.** [goint](https://github.com/ymmt2005/goint) is a separate open-source checker for Quint models, written in Go. Vergo uses it for the bounded check (`mode: bmc` or `both`) and `vergo temporal`. It goes to `.vergo/goint-0.4.0`, and the same rules apply to its integrity. Vergo needs exactly this version. It looks at `VERGO_GOINT_BIN` first, then for its own copy, and then for a `goint` on `PATH`.
- **Java.** You need Java 21 only if you choose Apalache for a bounded check, with [`bmc_backend: apalache`](quint-reference.md#choose-the-engine-for-the-bounded-check). Quint downloads Apalache at the first such check. Vergo's own copy of Quint keeps it in the same directory.

On other platforms, install Node and run `npm install -g @informalsystems/quint@0.35.0`. For goint, run `go install github.com/ymmt2005/goint/cmd/goint@v0.4.0` with Go 1.27.

## The skill for coding agents

Setup adds the [`vergo` skill](../skills/vergo/SKILL.md) to your module. A skill is a folder of instructions that an agent loads when a task needs them. This one covers which commands to run, what each result means, how to write a rule and what to report.

It also says who owns what. **You decide what must be true. The agent gets the code there, and tells you how far it got.** It can draft a rule, but the rule is a draft until you confirm that it says what you mean. It never weakens a rule, a contract or a model that you have accepted to make a check pass.

| File | Purpose |
| --- | --- |
| `.agents/skills/vergo/` | The skill, where Codex, Cursor, VS Code and other agents look for it |
| `.claude/skills/vergo` | A link to it, for Claude Code |
| `AGENTS.md` or `CLAUDE.md` | A short section for agents that do not load skills |

Commit all of them with your code.

- **Your instructions stay as they are.** If you have an `AGENTS.md`, a `CLAUDE.md` or a `.claude/CLAUDE.md`, setup adds the section to the end of it. It never changes or removes your text, and adds nothing to a file that already links to the skill. If you have none of these, it creates a short `AGENTS.md`.
- **To get the skill for a newer Vergo**, delete `.agents/skills/vergo` and run setup again. Setup never overwrites a skill that is there, because you may have changed it.
- **In a repository with several modules**, setup writes to the module that you run it in. Some agents find a skill in a subdirectory only when they work there.
- **Vergo v0.2.0 and older** write one file, `VERGO.md`, instead. The skill replaces it. If setup finds that file, it says what to delete.

You can also install the skill without Vergo, with a tool such as [`skills`](https://github.com/vercel-labs/skills): `npx skills add nickethier/vergo`. That gets the version on the main branch, which can describe commands that your release does not have yet.

The skill is an instruction, not a lock. Review changes to rules in a pull request as you would review changes to tests.

## For maintainers: changing the Lean version

Update the version, sizes and digests in [`internal/lean`](../internal/lean). GitHub publishes its own digest for each archive. Compare them with the ones in the source:

```sh
gh api repos/leanprover/lean4/releases/tags/v4.22.0 --jq '.assets[] | [.name, .size, .digest] | @tsv'
```

## For maintainers: changing the Quint version

Update the versions in [`pkg/shared/quint/bundle.go`](../pkg/shared/quint/bundle.go) and the sizes and digests in [`internal/quint/release`](../internal/quint/release/release.go). The evaluator version must be the one that the Quint release asks for, `QUINT_EVALUATOR_VERSION` in its source. Compare the digests with GitHub's:

```sh
gh api repos/quint-co/quint/releases/tags/v0.35.0 --jq '.assets[] | [.name, .size, .digest] | @tsv'
gh api repos/quint-co/quint/releases/tags/evaluator/v0.8.0 --jq '.assets[] | [.name, .size, .digest] | @tsv'
```
