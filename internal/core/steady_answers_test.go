package core_test

import (
	"encoding/json"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const steadySource = `package pay

import (
	"net/url"
	"os"
)

func HostOf(raw string) string {
	u, err := url.Parse(raw)
	if err != nil {
		return ""
	}
	return u.Host
}

func Mode() string { return os.Getenv("MODE") }
`

const steadyTests = `package pay

func RuleOnce(raw string) bool  { return HostOf(raw) == "" || Mode() == Mode() }
func RuleTwice(raw string) bool { return HostOf(raw) == HostOf(raw) }
func RuleBoth(raw string) bool  { return HostOf(raw) == HostOf(raw+"x") || Mode() == Mode() }
func RuleLoop(raws []string) bool {
	for _, raw := range raws {
		if HostOf(raw) == "b" {
			return true
		}
	}
	return true
}
`

// Only rules that can call url.Parse more than once assume that its answers stay
// the same, and only about url.Parse.
func TestSteadyAnswers(t *testing.T) {
	dir := t.TempDir()
	t.Setenv("GOWORK", "off")
	for name, text := range map[string]string{"go.mod": "module example.org/pay\n\ngo 1.26\n", "pay.go": steadySource, "pay_test.go": steadyTests} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	found, _, err := core.LoadRules(dir, nil)
	if err != nil {
		t.Fatal(err)
	}
	const assumed = "url.Parse gives the same answer for the same text: Go's URL settings (GODEBUG) do not change while the program runs."
	for _, rule := range found.Rules {
		p := rule.Program
		if p == nil {
			t.Errorf("%s: %+v", rule.Name, rule)
			continue
		}
		text := core.ModelAssumptions([]*core.Program{p})[core.UnknownCallsKey]
		if strings.Contains(text, assumed) != (rule.Name != "RuleOnce") {
			t.Errorf("%s assumes: %s", rule.Name, text)
		}
		var list core.RuleAssumptions
		list.Add("pay."+rule.Name, []string{text}, nil)
		if lines := list.Full(); len(lines) != 1 || !strings.HasPrefix(lines[0], text) {
			t.Errorf("%s reports %q, not %q", rule.Name, lines, text)
		}
		unrelated, _, _ := strings.Cut(text, "url.Parse gives")
		if strings.Contains(unrelated, "os.Getenv") != (rule.Name == "RuleOnce" || rule.Name == "RuleBoth") || strings.Contains(unrelated, "netip.ParseAddr") != (rule.Name == "RuleOnce") {
			t.Errorf("%s assumes: %s", rule.Name, text)
		}
		if err := core.Validate(p); err != nil {
			t.Errorf("%s: %v", rule.Name, err)
		}
		if err := core.OnlyForRules([]*core.Program{p}); err == nil || !strings.Contains(err.Error(), "netip.ParseAddr with Addr.Is4") {
			t.Errorf("%s: a Lean contract gives %v", rule.Name, err)
		}
		if _, _, err := core.RenderWithInterface(p, "auto"); err != nil {
			t.Errorf("%s: %v", rule.Name, err)
			continue
		}
		// The same program from a receipt shares the same functions.
		data, err := json.Marshal(p)
		if err != nil {
			t.Fatal(err)
		}
		var again core.Program
		if err := json.Unmarshal(data, &again); err != nil {
			t.Fatal(err)
		}
		if shared, other := core.SharedCopies(p), core.SharedCopies(&again); (len(shared) != 0) != (rule.Name != "RuleOnce") || !reflect.DeepEqual(shared, other) {
			t.Errorf("%s shares %v, and after JSON %v", rule.Name, shared, other)
		}
		if rule.Name != "RuleTwice" {
			continue
		}
		// Both calls ask the same questions, and the keys have the text.
		keys := map[string][]string{}
		for _, raw := range []string{"http://[1.2.3.4]/", "http://a:1:2"} {
			got, err := core.EvalAnswers(p, []core.Value{{Slice: words(raw)}}, 1<<12, func(a core.Answer) core.Value {
				key := make([]byte, len(a.Key))
				for i, x := range a.Key {
					key[i] = byte(x)
				}
				if a.Part == 0 {
					keys[raw] = append(keys[raw], string(key))
				}
				return core.Value{}
			})
			if err != nil || len(got) != 1 || got[0].Word != 1 {
				t.Errorf("RuleTwice(%q) = %v, %v", raw, got, err)
			}
		}
		if want := map[string][]string{"http://[1.2.3.4]/": {"\x00\x011.2.3.4", "\x00\x011.2.3.4"}, "http://a:1:2": {"\x00\x02", "\x00\x02"}}; !reflect.DeepEqual(keys, want) {
			t.Errorf("keys %q", keys)
		}
		// Another key in one place is not valid.
		changed := strings.Replace(string(data), `"Op":"steady","Type":"string","ID":2`, `"Op":"steady","Type":"string","ID":1`, 1)
		var wrong core.Program
		if err := json.Unmarshal([]byte(changed), &wrong); err != nil || changed == string(data) || core.Validate(&wrong) == nil {
			t.Errorf("a wrong key is valid: %v", err)
		}
	}
}

func words(s string) []uint64 {
	var out []uint64
	for _, c := range []byte(s) {
		out = append(out, uint64(c))
	}
	return out
}
