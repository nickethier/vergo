package options

import (
	"fmt"
	"log/slog"
	"net/http"
	"os"
	"strconv"
	"strings"
	"time"
	"unicode/utf8"
)

func buildHost(name, region string) string {
	r := os.Getenv("APP_REGION")
	if region != "" {
		r = region
	}
	return name + "." + r
}
func RuleGetenv(name, region string) bool {
	return region == "" || strings.HasSuffix(buildHost(name, region), "."+region)
}

type Opt func(*cfg)
type cfg struct {
	port    uint
	id      string
	timeout time.Duration
}
type client struct {
	hc *http.Client
	id string
}

func withPort(p uint) Opt {
	return func(c *cfg) {
		if p == 0 {
			p = 8080
		}
		c.port = p
	}
}
func withID(id string) Opt {
	return func(c *cfg) {
		if id == "" {
			id = "def"
		}
		c.id = id
	}
}
func withTimeout(d time.Duration) Opt { return func(c *cfg) { c.timeout = max(d, 0) } }
func makeClient(opts ...Opt) *client {
	c := cfg{port: 8080, id: "def", timeout: time.Second}
	for _, o := range opts {
		o(&c)
	}
	return &client{hc: &http.Client{Timeout: c.timeout}, id: c.id}
}
func RuleMultiOption(p uint, id string, d time.Duration) bool {
	c := makeClient(withPort(p), withID(id), withTimeout(d))
	return c != nil && c.hc != nil && c.hc.Timeout >= 0 && c.id != ""
}

func storeTag(m map[string]string, k string, v slog.Value) {
	if v.Kind() == slog.KindString {
		m[strings.ReplaceAll(k, " ", "_")] = v.String()
	}
}
func RuleSlogValue(k, v string) bool {
	m := map[string]string{}
	storeTag(m, k, slog.StringValue(v))
	return m[strings.ReplaceAll(k, " ", "_")] == v
}

func exportTags(pairs []string) map[string]string {
	env := map[string]string{}
	for _, kv := range pairs {
		if k, v, ok := strings.Cut(kv, "="); ok {
			env[k] = strings.TrimSpace(v)
		}
	}
	out := map[string]string{}
	add := func(k, v string) {
		if v != "" {
			out[k] = v
		}
	}
	add("app.name", env["APP"])
	return out
}
func RuleExportTags(pairs []string) bool {
	for k, v := range exportTags(pairs) {
		if v == "" || !strings.HasPrefix(k, "app.") {
			return false
		}
	}
	return true
}

func quoteWithStack(msg string) string {
	var stack [128]byte
	return "_msg=" + string(strconv.AppendQuote(stack[:0], msg))
}
func RuleStackBuf(msg string) bool {
	return strings.HasPrefix(quoteWithStack(msg), "_msg="+strconv.Quote(msg))
}

func trimParts(s string) string {
	parts := strings.Split(s, ".")
	for i, p := range parts {
		if len(p) > 4 {
			parts[i] = p[:4]
		}
	}
	return strings.Join(parts, ".")
}
func RuleMutateSplit(s string) bool {
	for _, p := range strings.Split(trimParts(s), ".") {
		if len(p) > 4 {
			return false
		}
	}
	return true
}

func prefixUpToDigits(s string) string {
	parts := strings.Split(s, "-")
	for i, p := range parts {
		if i == 0 {
			continue
		}
		if d := len(p) - len(strings.TrimLeft(p, "0123456789")); d > 0 {
			return strings.Join(parts[:i], "-") + "-" + p[:d]
		}
	}
	return ""
}
func RuleSplitTrimJoin(s string) bool {
	r := prefixUpToDigits(s)
	return r == "" || (strings.HasPrefix(s, r) && strings.Contains(r, "-"))
}

func splitPath(p string) (string, string) {
	pos := strings.IndexRune(p[1:], '/')
	if pos < 1 || pos+1 >= len(p)-1 {
		panic(fmt.Sprintf("bad path %s", p))
	}
	pos++
	return p[1:pos], p[pos+1:]
}
func RuleIndexRuneSplit(a, b string) bool {
	if a == "" || b == "" || strings.Contains(a, "/") {
		return true
	}
	x, y := splitPath("/" + a + "/" + b)
	return x == a && y == b
}

func clipUTF8(s string, maxBytes int) string {
	const suffix = "…"
	if maxBytes <= 0 {
		return ""
	}
	trunc := len(s) > maxBytes
	if trunc {
		s = s[:maxBytes]
	}
	out := strings.ToValidUTF8(s, "")
	if !trunc && len(out) <= maxBytes {
		return out
	}
	if maxBytes < len(suffix) {
		for len(out) > maxBytes {
			_, sz := utf8.DecodeLastRuneInString(out)
			out = out[:len(out)-sz]
		}
		return out
	}
	for limit := maxBytes - len(suffix); len(out) > limit; {
		_, sz := utf8.DecodeLastRuneInString(out)
		out = out[:len(out)-sz]
	}
	return out + suffix
}
func RuleUTF8ClipSuffix(s string, n int) bool {
	got := clipUTF8(s, n)
	return utf8.ValidString(got) && ((n <= 0 && got == "") || (n > 0 && len(got) <= n))
}
