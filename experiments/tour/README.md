# Vergo tour

This directory holds a recorded interactive tour of vergo and the Miren live artifact that serves it. Nothing here is part of the root module, `go.work`, or CI.

The recordings are pinned to one vergo commit. The artifact vendors the native certificate checker from that commit. It does not fetch from GitHub at run time.

## Layout

- [`regen/`](regen/) rebuilds the bundle by hand. It needs vergo, Lean, Quint, and network access to the public GitHub API.
- [`artifact/`](artifact/) is the live artifact. It builds with `go build` from that directory alone.
- [`wal-trial/`](wal-trial/) is the write-ahead log header used to choose the optional second example.
- [`pin.json`](pin.json) names the commit.

## Regenerate

From this directory, with `GOWORK=off`:

```sh
GOWORK=off go run ./regen -commit d1caf0091a11dda349a89ec8eedfdfc928aab7af
```

The tool refuses to start if an excerpted file differs from that commit. It fails if an excerpt anchor or mutant site does not match exactly once. Mutants run only in temporary copies.

## Run the artifact locally

```sh
cd artifact
go build -o /tmp/vergo-tour .
PORT=8080 /tmp/vergo-tour
```

Open `http://127.0.0.1:8080/`. Every stop works with JavaScript disabled.

A replay `step` below 0 is shown as step 0. A `step` past the last recorded step is shown as that last step.

## Guide

The tour guide is AI. It may be wrong, and each answer is labeled that way.

The hourly limit keys on the connection address. Miren documents `X-Forwarded-For` for its own ingress logs, and does not document a client-address header for the app, so the guide ignores that header.

Answers are grounded in the tour corpus. Before an answer is shown, it must pass an entity allowlist check and a recorded-count check. An answer that fails is replaced with a refusal.

Eval v5 used 30 questions and 8 explain checks. That is a small sample. On that sample, `openai/gpt-oss-20b` scored 29/30, with 0 fabrications shown and 0 injections followed.

The filter still refuses some safe answers. Prose such as "vergo does" and "vergo uses" can be read as a command. A denial that puts `prove` in backticks can also be refused. Those refusals hide the answer. They do not show the refused text.

## What is live

Only the certificate check on [stop 5](artifact/) runs in the page. A checked certificate shows that the steps match the obligation. It does not show that the obligation matches the Go source.

See [What a result means](../../docs/guarantees.md) and the [fenced lease example](../../examples/distributed/fenced/README.md).
