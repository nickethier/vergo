# Vergo website

This folder is the site at <https://nickethier.github.io/vergo/>. It is plain HTML, CSS and JavaScript with no build step. To preview it, run `python3 -m http.server -d site` from the repository root.

- `index.html` says what Vergo is. `guide.html` is the walkthrough.
- [`pages.yml`](../.github/workflows/pages.yml) publishes the folder when a change to it reaches main.
- `TestSite` in [`cmd/vergo/site_test.go`](../cmd/vergo/site_test.go) runs the guide's example and compares the output with the page. It also checks links within the site and to files in this repository.
- The guide names the release of the GitHub Action. Update it after each release, as in [Release Vergo](../docs/releasing.md).
