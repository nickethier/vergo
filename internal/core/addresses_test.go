package core_test

import (
	"fmt"
	"math/rand/v2"
	"net/netip"
	"net/url"
	"reflect"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/core/testdata/addresses"
)

// addressTexts are addresses that take each path through net/url. Those in
// unknownAddresses need an answer that Vergo does not know: an address in
// brackets, or an http host with two colons.
var addressTexts = []string{
	"", "*", "/", "//", "///a", "//h", "//h/p", "a:b", ":a", "1a:b", "a/b:c", "a b://h",
	"http://h", "HTTP://H/p?q=1#f", "http:/p", "http:", "mailto:a@b", "http://h?", "http://h??", "http://h#", "h?a#b%zz", "h#%41", "#%2f",
	"http://u@h", "http://u:p@h/", "http://u:p@q@h/", "http://%41:%zz@h", "http://a/b@c", "http://u^@h",
	"http://h:80", "http://h:", "http://h:x", "http://:80", "db://a:1,b:2", "db://a:1,b:x",
	"http://%41", "http://%e2%82%ac", "http://h%25", "http://h h", "http://a\\b", "/%2f", "/%", "/%4", "/a%20b", "/a b", "/é",
	"http://a\x00", "\x7f", "http://h/\n", "http://]", "http://a]",
}

var unknownAddresses = []string{
	"http://[::1]", "http://[::1]:80/", "http://[::1]:x", "http://[fe80::1%25en0]", "http://[fe80::1%25%41 ]:8", "http://[1.2.3.4]",
	"http://[::1", "http://a[::1]", "http://[]", "http://[%zz]", "http://a:1:2", "https://a:b:1", "https://a:1:b",
}

// addressAnswers answers the questions of net/url about the address in s as Go
// does. The names of the calls are those of the report.
func addressAnswers(s string) func(core.Answer) core.Value {
	return func(a core.Answer) core.Value {
		if a.Call == "the setting urlstrictcolons" {
			return core.Value{} // It is not in the environment of this test.
		}
		_, in, _ := strings.Cut(s, "//")
		in = in[:strings.IndexAny(in+"/", "/?#")]
		in, _ = url.PathUnescape(in[strings.LastIndex(in, "[")+1 : strings.LastIndex(in, "]")])
		addr, err := netip.ParseAddr(in)
		if a.Part == 0 {
			return core.Value{Word: bitWord(addr.Is4())}
		}
		return core.Value{Word: bitWord(err != nil)}
	}
}

func TestAddresses(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	compareFunctions(t, "./testdata/addresses", map[string]any{
		"QueryEscape": addresses.QueryEscape, "PathEscape": addresses.PathEscape, "QueryUnescape": addresses.QueryUnescape,
		"PathUnescape": addresses.PathUnescape,
	}, func(reflect.Type) any {
		return []string{"", "a", "a b", "+", "%2b%20+", "%", "%4", "%zz", "a&b=c/d", "é\xff\x00", strings.Repeat("~ ", 40), strings.Repeat("%", 22), strings.Repeat("a", 64) + " "}
	})
}

// The evaluator runs the same model as Lean, but fast enough for many texts.
func TestAddressesAgainstGo(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	parts := []string{"http", "https", "db", ":", ":", "/", "/", "//", "://", "?", "#", "@", "%41", "%2F", "%2", "%zz", "a", "B", "1", "80", " ", "+", "&", "=", ".", "..", "é", "\xff", "\x01", "]", "~", "\"", "\\"}
	random := rand.New(rand.NewPCG(1, 11))
	texts := slices.Concat(addressTexts, unknownAddresses)
	for range 300 {
		var b strings.Builder
		for range random.IntN(12) {
			b.WriteString(parts[random.IntN(len(parts))])
		}
		texts = append(texts, b.String())
	}
	for name, f := range map[string]any{
		"Host": addresses.Host, "Parts": addresses.Parts, "Flags": addresses.Flags, "QueryEscape": addresses.QueryEscape,
		"PathEscape": addresses.PathEscape, "QueryUnescape": addresses.QueryUnescape, "PathUnescape": addresses.PathUnescape,
	} {
		t.Run(name, func(t *testing.T) {
			p := evalLoad(t, "./testdata/addresses", ".", name)
			for _, s := range texts {
				in, _ := encodeValue(reflect.ValueOf(s))
				var want []core.Value
				for _, r := range reflect.ValueOf(f).Call([]reflect.Value{reflect.ValueOf(s)}) {
					v, _ := encodeValue(r)
					want = append(want, v)
				}
				got, err := core.EvalAnswers(p, []core.Value{in}, 1<<20, addressAnswers(s))
				if err != nil || !sameValues(got, want) {
					t.Fatalf("%s(%q): got %v, %v, want %v", name, s, got, err, want)
				}
			}
		})
	}
}

// The report about a call of netip.ParseAddr also says that a proof supports it.
// Reports about other unknown calls do not.
func TestAddressAssumption(t *testing.T) {
	const text = "These calls run code that Vergo does not know: %s. The proof lets each of them return any value of its type, unrelated to all other calls. Vergo assumes that every such call returns, which excludes a panic, and that it changes nothing that the checked code uses."
	for call, supported := range map[string]bool{"netip.ParseAddr with Addr.Is4": true, "Store.Count": false} {
		var a core.RuleAssumptions
		a.Add("Rule", []string{fmt.Sprintf(text, call)}, nil)
		lines := a.Lines()
		if len(lines) != 1 || !strings.Contains(lines[0], call) || strings.Contains(lines[0], "Separate proofs support this") != supported {
			t.Errorf("%s: %q", call, lines)
		}
	}
}
