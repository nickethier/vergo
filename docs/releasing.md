# Release Vergo

A release has two tags on one commit: `vX.Y.Z` for the `vergo` command, and `pkg/vX.Y.Z` for the [library for model tests](quint-testing.md), which is a Go module of its own. Pushing `vX.Y.Z` publishes the release. The [release workflow](../.github/workflows/release.yml) checks the tag, builds the archives and creates the GitHub release.

1. Write the release notes in `docs/releases/vX.Y.Z.md` and merge them to main. In the same pull request, update the version in the README and `docs`, and remove the notes that say a feature is not released yet: `git grep -n -e "@main" -e "in a release yet" -- "*.md"`. Also raise the version of the library to `vX.Y.Z` in the root `go.mod` and in the `replace` line of `go.work`. A test fails if they differ. The tag does not exist until step 4, so say which version a feature needs instead of calling it released. Without that file, GitHub generates notes from the merged pull requests.
2. Wait for [Vergo CI](https://github.com/nickethier/vergo/actions/workflows/verify.yml) to pass on the main commit you want to release. Later merges do not cancel that run once it has started. If a later merge replaced it while it waited, its page says it was cancelled: choose **Re-run all jobs** there. A run started that way is never replaced.
3. Wait for a [Vergo Nightly](https://github.com/nickethier/vergo/actions/workflows/nightly.yml) run to pass on the same commit. Only that run checks the tests on the older Go release and the [proofs about Go's own library](../stdlib/README.md), and that no [benchmark rule](testing-and-ci.md#coverage-pages) that the last release settled got lost, and that [scans](testing-and-ci.md#coverage-pages) did not get much slower. To start one while the commit is the latest on main, use **Run workflow** on that page. The release workflow refuses a commit that is not on main or is missing either run. If the latest commit is a refresh of the [coverage pages](testing-and-ci.md#coverage-pages), tag that one: the runs of the commit below it count too.
   Also start [Vergo macOS](https://github.com/nickethier/vergo/actions/workflows/macos.yml) there. That starts the full validation. The release workflow does not wait for it, but a failure means that proofs do not work on a Mac.
4. Tag that commit twice and push both tags, the one of the library first.

   ```sh
   git fetch origin
   git tag -a pkg/v0.5.0 -m "Vergo library v0.5.0" COMMIT
   git tag -a v0.5.0 -m "Vergo v0.5.0" COMMIT
   git push origin pkg/v0.5.0
   git push origin v0.5.0
   ```

   The order matters. The first tag starts nothing. The second starts the release workflow, which refuses to publish unless `pkg/v0.5.0` is on the same commit, because `go install` of the command downloads the library in that version, and `vergo connect` tells users to download the library in the version of their command. If the workflow failed for that reason, push the missing tag and rerun it.

5. When the workflow finishes, check the install with `go install github.com/nickethier/vergo/cmd/vergo@v0.5.0` and `vergo version`. Then run `vergo verify` in `examples/models/deadline` from a checkout of that tag, which downloads the library.
6. Update the version in `site`. The website deploys as soon as that merges, which is why it comes after the tag.

If a published version can report a false rule as proved, add it to `retract` in `go.mod` and say in the notes which rules are affected. The Go command reads `retract` from the newest release.

A tag with a suffix, such as `v0.2.0-rc.1`, becomes a prerelease. Give the library the same suffix. Treat a pushed tag as permanent. The Go module proxy keeps the first copy it sees, so fix a bad release with a new version instead of moving the tag.

The tag is also the version of the [GitHub Action](github-action.md), which builds Vergo from the source at its own ref. Update the version in that guide and in the README in the release notes pull request. Listing the action in the GitHub Marketplace is a separate choice on the release page.

## What the release workflow checks

- The tag is a semantic version, and its commit is on main.
- `go.mod` requires the library in version `vX.Y.Z`.
- `pkg/vX.Y.Z` exists and is on the same commit.
- Vergo CI and Vergo Nightly have passed on that commit. Vergo CI includes the `library` job, which tests the library on Go 1.25 and fails if it gets another requirement than goint.
- No issue with the label [`main-failure`](testing-and-ci.md#failures-on-main) is open. The hunt tries other functions every time, so a later run that passes does not settle what an earlier one found.

## Versions and Go releases

The Go command stamps the version into the binary from the tag, for both `go install` and the archives. There is no version constant to update.

The archives use the library of the checkout, through `go.work`. They are built with the newest Go release in the [CI matrix](testing-and-ci.md#supported-go-releases). A Vergo binary may fail to load code for a Go release newer than the one that built it, so publish a new version when a new Go release joins the matrix, and update the Go version in the release workflow in the same pull request.

## Signing for macOS

The macOS archives are not signed or notarized, so macOS can refuse a `vergo` that was downloaded with a browser. `go install` is not affected. To change that:

1. Join the Apple Developer Program, which costs 99 US dollars a year, and create a Developer ID Application certificate.
2. Store the certificate, its password and an App Store Connect API key as secrets that only the release workflow can read.
3. In the release workflow, sign both binaries on a macOS runner with `codesign --options runtime --timestamp` before they are packed, and send them to Apple with `xcrun notarytool submit --wait`. Apple's answer cannot be attached to a plain binary, so a Mac asks Apple about it on the first start.

## Try the build locally

```sh
sh scripts/build-release.sh /tmp/vergo-dist
```

The output directory must be empty and outside the checkout. Pull requests that change the workflow or this script run the same build without publishing.
