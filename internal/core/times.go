package core

import (
	"crypto/sha256"
	_ "embed"
	"encoding/hex"
	"encoding/json"
	"go/types"
	"maps"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// Times.lean defines what the functions of package time compute, in a form that a
// proof can use. The models of their source are far too large for that: Add alone
// takes 60 pages of bit operations on the fields of a Time.
//
//go:embed Times.lean
var timeDefinitions string

const timeRecord = "record:time.Time"

type shortTime struct{ digest, definition string }

// shortTimes gives the short definitions, with the digest of the IR that each one
// stands for. TestTimeSource proves in Lean that a definition and the model of its
// function agree on valid times. A Go release that changes the source of a
// function changes its digest, and rules then use the model of the source.
var shortTimes = map[string]shortTime{
	"Time.Add":       {"16b8b3943f843212f9e4389c91256cdf8937ed2669383ac5e89b0f31fd0d5efc", "add"},
	"Time.Sub":       {"ef12478c5a920c4d7929a0c82d3453439fa36e35b7fc997b9b82a6ae871bdebc", "sub"},
	"Time.Before":    {"5e6eb407d22efae83ab3264e654d02a9ac099c6f7acaef25f4376875c14d3a6f", "before"},
	"Time.After":     {"1419685433a2bac77c6aea2466d922bbcfd89fe887a845795f5fc735d6145d4b", "after"},
	"Time.Equal":     {"c3654d594554b353228feb8c1e9edf542cf923c25d053924ed6a5a941c605cc7", "equal"},
	"Time.Compare":   {"107bb2ccd691c6768ad213575220d84a6908a6863ec7ae0a11d67dc3010d5242", "compare"},
	"Time.IsZero":    {"4cc4448fe2d44a3db2e295d53ede0a602e91f47fff940f4f9768ff5265c619f3", "isZero"},
	"Time.Unix":      {"bbf894016a28e637da3e35da525f9a3632902f29b2fa2f0d10732edb5857ceaf", "unix"},
	"Time.UnixMilli": {"aa66158dc04f61fd10d86a4e035d2c6922c62a6de392526618027e4a63c5efcc", "unixMilli"},
	"Time.UnixMicro": {"a2ae8ea553806c05ec76cd40a9401e61f36607ceb70113edc386a98f25574cac", "unixMicro"},
	"Time.UnixNano":  {"e48d5e177e24ca88ddb1bcd93e5d18df2a765c06c340d0e12b7dcc91c77a512f", "unixNano"},
	"Time.UTC":       {"95e047af517d67597a2113f9be5679f8fd1a5087b2d02e2fd1281065afbf8922", "utc"},
	"Unix":           {"c7d38d28c41a84e841bcb36a015a3be71bb7d8e1b3deec220c28d84bd08b621a", "fromUnix"},
	"UnixMilli":      {"4448c7297ac4e26da5bf7ffb2c380214c531413a393beabca556b9db96a7f318", "fromMilli"},
}

// TimeDefinitions returns the short definitions for the Lean structure that models
// a time.Time.
func TimeDefinitions(structure string) string {
	return strings.ReplaceAll(timeDefinitions, "TIME", structure)
}

// TimeFunctions lists the functions that have a short definition.
func TimeFunctions() []string { return slices.Sorted(maps.Keys(shortTimes)) }

// ShortTime names the short definition of p, if its source is the known one.
func ShortTime(p *Program) string {
	short, ok := shortTimes[p.Function]
	if !ok || p.Package != "time" {
		return ""
	}
	data, err := json.Marshal(p)
	if err != nil {
		return ""
	}
	if sum := sha256.Sum256(data); hex.EncodeToString(sum[:]) != short.digest {
		return ""
	}
	return short.definition
}

// shortenTimes selects short definitions for a rule and the functions it calls.
// They need the layout that a time has on 64-bit targets.
func (p *Program) shortenTimes() {
	r, ok := p.anyRecord(timeRecord)
	if !ok || p.Bits != 64 || !slices.Equal(r.Fields, []Field{{Name: "wall", Type: "uint64"}, {Name: "ext", Type: "int64"}}) {
		return
	}
	p.validTimes = true
	var visit func(*Program)
	visit = func(q *Program) {
		q.timeAnswers = true
		if q.short = ShortTime(q); q.Shortened() {
			return
		}
		for _, callee := range q.Callees {
			visit(callee)
		}
	}
	p.timeAnswers = true
	for _, callee := range p.Callees {
		visit(callee)
	}
}

func isTime(t types.Type) bool {
	named, ok := types.Unalias(t).(*types.Named)
	return ok && named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == "time" && named.Obj().Name() == "Time"
}

func hasShortTime(f *ssa.Function) bool {
	if f.Pkg == nil || f.Pkg.Pkg.Path() != "time" || f.Parent() != nil {
		return false
	}
	name := f.Name()
	if recv := f.Signature.Recv(); recv != nil {
		if !isTime(recv.Type()) {
			return false
		}
		name = "Time." + name
	}
	return shortTimes[name].definition != ""
}

// lowerTime gives a rule whose pointers are values the same model of f as any
// other rule. Its helpers change a Time through a pointer, which is not nil.
func (g *graph) lowerTime(f *ssa.Function) (*Program, error) {
	h := g.fresh()
	h.fieldMaps = g.fieldMaps
	return h.lower(f, false)
}

// anyRecord finds a struct that p or a function it calls uses.
func (p *Program) anyRecord(key string) (Record, bool) {
	if r, ok := p.Records[key]; ok {
		return r, true
	}
	for _, callee := range p.Callees {
		if r, ok := callee.anyRecord(key); ok {
			return r, true
		}
	}
	return Record{}, false
}

// Shortened reports whether rules use a short definition in place of the model of
// p, which then has no agreement with the IR of its own.
func (p *Program) Shortened() bool { return p.short != "" }

func (p *Program) usesShortTimes() bool {
	return p.Shortened() || slices.ContainsFunc(p.Callees, (*Program).usesShortTimes)
}

// asksForTimes reports whether p, or a function that it calls, gets a time from
// unknown code.
func (p *Program) asksForTimes() bool {
	return visitExpressions(p, func(e *Expr) bool {
		return e.Op == timePartOp || e.Op == answerOp && p.leadsTo(e.Type, timeRecord, map[string]bool{})
	}) || slices.ContainsFunc(p.Callees, (*Program).asksForTimes)
}

const (
	timeValuesAssumption  = "Every time.Time in the input is well formed: its nanosecond part is below one billion, as in every time that package time makes. Only decoding damaged data, or unsafe code, gives another one."
	timeAnswersAssumption = "Every time.Time in the input, and every one that a call to unknown code returns, is well formed: its nanosecond part is below one billion, as in every time that package time makes. Only decoding damaged data, or unsafe code, gives another one."
	shortTimesAssumption  = "Go's time functions are replaced by shorter definitions that compute the same. Vergo's own tests prove that in Lean, from the source of each function. vergo verify checks that your Go has the same source, but does not repeat that proof."
	timeValuesKey         = "time_values"
	timeDefinitionsKey    = "time_definitions"
)

func (p *Program) timeAssumptions(out map[string]string) {
	switch inputs := p.holdsRecord(p.Inputs, timeRecord); {
	case p.asksForTimes():
		out[timeValuesKey] = timeAnswersAssumption
	case inputs:
		out[timeValuesKey] = timeValuesAssumption
	}
	if p.usesShortTimes() {
		out[timeDefinitionsKey] = shortTimesAssumption
	}
}

// renderShort applies the short definition to the inputs.
func (v *view) renderShort() string {
	made, read := app("implementation", v.names), app("interpreted", v.names)
	return define("implementation", v.bind, v.out, app("Vergo.Time."+v.p.short, v.names)) +
		define("interpreted", v.bind, v.out, made) +
		"def Agreement : Prop := " + forall(v.bind, made+" = "+read) + "\n" +
		"theorem validated : Agreement := by unfold Agreement; intros; rfl\n" +
		"theorem implementation_eq_interpreted" + v.bind + " : " + made + " = " + read + " := rfl\n"
}
