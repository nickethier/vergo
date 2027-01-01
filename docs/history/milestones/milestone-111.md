# Milestone 111 — Web addresses
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m111_url/probes.go) · [Rejected functions](../../../testdata/conformance/m111_url/rejected.go) · [Rules](../../../testdata/rules/shop/addresses_test.go)

Services take addresses apart and put user input into links:

```go
func AfterLogin(raw string) string {
	u, err := url.Parse(raw)
	if err != nil || u.Scheme != "https" || u.Host != "shop.example" {
		return "/"
	}
	return raw
}

func SearchLink(text string) string { return "/search?q=" + url.QueryEscape(text) }
```

Vergo rejected both. It now models `url.Parse`, `url.QueryEscape`, `url.PathEscape`, `url.QueryUnescape` and `url.PathUnescape`, and `vergo verify` proves rules about code that uses them.

## How the source is translated

`url.Parse` calls about 40 functions of Go's library. Vergo translates them from the source in the installed Go release, with [a few small edits](../../../internal/core/address_source.go) that do not change what they return. For example, `setPath` writes two fields through a pointer, and in the edited source it returns two texts. If a Go release does not have each of these places exactly once, Vergo reads the source as it is. It then rejects the function, and says why.

Three things that `url.Parse` asks are not translated: `netip.ParseAddr` and `Addr.Is4` for a host in brackets, and the debug setting `urlstrictcolons` for an `http` host with several colons. Vergo treats them as [calls to code that it does not know](milestone-105.md). A proof holds whatever they answer. Every report about such code names them, and states the assumption that they return without a panic and change nothing.

## What the prover knows

* **`url.Parse`** ends without a panic for every text. It returns either an error and nil, or a URL and no error.
* **A constant address**, such as `url.Parse("https://pay.example/done")`, has an exact result, unless it needs one of the three answers.
* **`QueryEscape` and `PathEscape`** return a text that is as long as the input or up to three times as long. The prover knows which bytes can be in it: no `&`, `=`, `#`, `/` or space in a query, and no `/`, `?`, `#` or space in a part of a path. A text of letters and digits stays the same.
* **`QueryUnescape` and `PathUnescape`** return a text that is not longer than the input, or an error and an empty text. A text without `%` and `+` stays the same.

So it proves that `AfterLogin` returns `/` or the address it was given, that a user's text cannot add a second parameter to `SearchLink`, and that a tag stays one part of a path.

`PathEscape` keeps `&` and `=`. A rule that says otherwise is reported as `broken`.

The proofs assume that a string is shorter than 2^56 bytes where they need it, and reports say so. They cover 64-bit targets. A rule about `url.Parse` takes Lean one to two minutes, mostly to read the model, so its time limit is five minutes unless you set `-timeout`.

## What stays unproved

* What is in the URL of an unknown text. For example, 20 million random addresses gave no `u.Host` with a slash, but Vergo has no proof that there is none.
* That a text survives `QueryEscape` followed by `QueryUnescape`.
* That two calls with the same address return the same. The debug setting could change in between, so this rule is not true for every run.

## Model boundary

| Use | Why |
|---|---|
| `URL.String`, `URL.Query`, `url.ParseQuery`, `url.Values` | They pass a builder to a method, or fill a map of slices |
| The message of an error from `net/url` | It quotes the address with `strconv.Quote`, which works by itself since [milestone 124](milestone-124.md) |
| Edits to the source while `net/url` itself is checked | Vergo then reads it as it is |

## Checks

* Seven functions run on 360 addresses, most of them random, and return the same as compiled Go. The test answers the three questions as Go does.
* The functions that escape and unescape also agree in both Lean models, on linux/amd64 and linux/386.
* The prover tests hold rules that are almost true: a host that never ends in `%`, a host that never keeps two colons, or two calls that agree. All of them stay unproved.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test ./internal/core -run TestAddresses
go test ./cmd/vergo -run 'AddressRules|TestEscapeRules|TestConformance$/m111'
```
