package core

import (
	"bytes"
	"go/ast"
	"go/parser"
	"go/token"
	"path/filepath"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
)

// Vergo reads package net/url with a few small edits. The functions return the
// same as before:
//
//   - escape puts a short result in an array of its own and a long one in a new
//     slice. Nothing keeps either, so the slice does for both. copy(t, s) becomes
//     a loop, and t is never shorter than s.
//   - setPath and setFragment write two fields of the URL that parse and Parse
//     have just made, and that nobody else has. Now they return the two texts.
//   - The end of parse is a function of its own, which starts with a copy of the
//     URL so far. That URL is not used again.
//   - parseHost asks two questions through functions of their own: whether a text
//     is an IP address, and how a debug setting is set. Vergo does not know the
//     answers. See addressQuestion.
//
// If the source of the installed Go release does not have each of these places
// once, Vergo reads it as it is. It also does that when net/url is itself under
// proof.
const addressPackage = "net/url"

// addressQuestions are the functions whose answers Vergo does not know, and how
// reports name them.
var addressQuestions = map[string]string{"vergoIsIPv4": "netip.ParseAddr with Addr.Is4", "vergoOldColons": "the setting urlstrictcolons"}

// addressQuestion returns the name for reports if f is one of these functions.
func addressQuestion(f *ssa.Function) string {
	if f != nil && f.Pkg != nil && f.Pkg.Pkg.Path() == addressPackage && f.Signature.Recv() == nil {
		return addressQuestions[f.Name()]
	}
	return ""
}

var addressEdits = [][2]string{
	{`
	var buf [64]byte
	var t []byte

	required := len(s) + 2*hexCount
	if required <= len(buf) {
		t = buf[:required]
	} else {
		t = make([]byte, required)
	}
`, `
	t := make([]byte, len(s)+2*hexCount)
`},
	{`
		copy(t, s)
		for i := 0; i < len(s); i++ {
			if s[i] == ' ' {
`, `
		for i := 0; i < len(t) && i < len(s); i++ {
			t[i] = s[i]
		}
		for i := 0; i < len(s); i++ {
			if s[i] == ' ' {
`},
	{`
	if err = url.setFragment(frag); err != nil {
		return nil, &Error{"parse", rawURL, err}
	}
	return url, nil
}
`, `
	plain, raw, err := vergoDecoded(frag, encodeFragment)
	if err != nil {
		return nil, &Error{"parse", rawURL, err}
	}
	whole := *url
	whole.Fragment, whole.RawFragment = plain, raw
	return &whole, nil
}
`},
	{`
	if (url.Scheme != "" || !viaRequest && !strings.HasPrefix(rest, "///")) && strings.HasPrefix(rest, "//") {
`, `
	return vergoRest(*url, rest, viaRequest)
}

func vergoRest(given URL, rest string, viaRequest bool) (*URL, error) {
	url := new(URL)
	*url = given
	var err error
	if (url.Scheme != "" || !viaRequest && !strings.HasPrefix(rest, "///")) && strings.HasPrefix(rest, "//") {
`},
	{`
	if err := url.setPath(rest); err != nil {
		return nil, err
	}
	return url, nil
}
`, `
	url.Path, url.RawPath, err = vergoDecoded(rest, encodePath)
	if err != nil {
		return nil, err
	}
	return url, nil
}

func vergoDecoded(text string, mode encoding) (plain, raw string, err error) {
	plain, err = unescape(text, mode)
	if err != nil {
		return "", "", err
	}
	if again := escape(plain, mode); text == again {
		return plain, "", nil // Default encoding is fine.
	}
	return plain, text, nil
}

func vergoIsIPv4(text string) (bool, error) {
	addr, err := netip.ParseAddr(text)
	return addr.Is4(), err
}

func vergoOldColons() bool {
	old := urlstrictcolons.Value() == "0"
	if old {
		urlstrictcolons.IncNonDefault()
	}
	return old
}
`},
	{`
		addr, err := netip.ParseAddr(unescapedHostname)
`, `
		is4, err := vergoIsIPv4(unescapedHostname)
`},
	{`
		if addr.Is4() {
`, `
		if is4 {
`},
	{`
				if urlstrictcolons.Value() == "0" {
					urlstrictcolons.IncNonDefault()
`, `
				if vergoOldColons() {
`},
}

// addressBodies are what setPath and setFragment have to do for vergoDecoded to
// stand for them.
var addressBodies = []string{`
func (u *URL) setPath(p string) error {
	path, err := unescape(p, encodePath)
	if err != nil {
		return err
	}
	u.Path = path
	if escp := escape(path, encodePath); p == escp {
		// Default encoding is fine.
		u.RawPath = ""
	} else {
		u.RawPath = p
	}
	return nil
}
`, `
func (u *URL) setFragment(f string) error {
	frag, err := unescape(f, encodeFragment)
	if err != nil {
		return err
	}
	u.Fragment = frag
	if escf := escape(frag, encodeFragment); f == escf {
		// Default encoding is fine.
		u.RawFragment = ""
	} else {
		u.RawFragment = f
	}
	return nil
}
`}

// editedAddresses returns the edited source of net/url, or src itself.
func editedAddresses(src []byte) []byte {
	out := src
	for _, b := range addressBodies {
		if bytes.Count(src, []byte(b)) != 1 {
			return src
		}
	}
	for _, e := range addressEdits {
		if bytes.Count(out, []byte(e[0])) != 1 {
			return src
		}
		out = bytes.Replace(out, []byte(e[0]), []byte(e[1]), 1)
	}
	return out
}

func parseWithEdits(fset *token.FileSet, name string, src []byte) (*ast.File, error) {
	if strings.HasSuffix(filepath.ToSlash(name), "/src/net/url/url.go") && !bytes.Contains(src, []byte("vergo")) {
		src = editedAddresses(src)
	}
	if strings.HasSuffix(filepath.ToSlash(name), "/src/time/time.go") {
		src = editedTimes(src)
	}
	if strings.HasSuffix(filepath.ToSlash(name), "/src/slices/slices.go") {
		src = editedSlices(src)
	}
	return parser.ParseFile(fset, name, src, parser.AllErrors|parser.ParseComments)
}

// loadPackages loads the packages with their dependencies.
func loadPackages(cfg *packages.Config, patterns ...string) ([]*packages.Package, error) {
	edited := *cfg
	edited.ParseFile = parseWithEdits
	ps, err := packages.Load(&edited, patterns...)
	if err == nil && slices.ContainsFunc(ps, func(p *packages.Package) bool { return p.PkgPath == addressPackage || p.PkgPath == slicePackage }) {
		return packages.Load(cfg, patterns...)
	}
	return ps, err
}
