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

// Dates.lean does the same for the functions that use the calendar or a time zone.
//
//go:embed Dates.lean
var dateDefinitions string

type shortTime struct {
	digest, definition string
	date               bool // Dates.lean has the definition
}

// shortTimes gives the short definitions, with the digest of the IR that each one
// stands for. TestTimeSource proves in Lean that a definition and the model of its
// function agree on valid times. A Go release that changes the source of a
// function changes its digest, and rules then use the model of the source.
var shortTimes = map[string]shortTime{
	"Time.Add":        {"57ba4ebe407791a98c489d7683b8f0d1919373bcaf9612f1246d6e4f9c4e6c51", "add", false},
	"Time.Sub":        {"633ecd61fb898775a9247a674292a0653af58beecc567e38297bca9a2b0e38f5", "sub", false},
	"Time.Before":     {"bb027121fc32f0ea594e1837d23141c027da53efed0311cee062618b4d5bae8e", "before", false},
	"Time.After":      {"7d63cacb3a2cb5890ed466adf8ef89cdeb6c8b9bdefbd6407888ddadbc80b25c", "after", false},
	"Time.Equal":      {"f8d9d43d8fe8d037054eedf63776e7ee32b8afc9c4baa19811faf771da2d5bfa", "equal", false},
	"Time.Compare":    {"309b316157e721ac3928bc9069bf84c2c4b50790c49f9cf5f11de33ae5ffdc4b", "compare", false},
	"Time.IsZero":     {"8fb6863aa834530692cd7b266b01a5943579d430d629e9903200d6ec87b2c44e", "isZero", false},
	"Time.Unix":       {"31b8b78daec55ec8b804fd5d924129eed88266d72063ed277c2baa675054523a", "unix", false},
	"Time.UnixMilli":  {"ef4a6c563a2e53ef39424c8f1690a4e42b625f56033befa9c58dd06c90c6a84e", "unixMilli", false},
	"Time.UnixMicro":  {"75931b13ec6ebdba33d3957d757005204907aac38f2320c0b1b9ba9fb56947b9", "unixMicro", false},
	"Time.UnixNano":   {"d68688e7db7a769c778fbabdd984bad3322b8f65449c8cf02ff96830f787c92d", "unixNano", false},
	"Time.Nanosecond": {"1c55e4ef72aaaa74364e2b9603469cd43371db540bf8c020084a0a09831c7bf0", "nano", false},
	"Time.UTC":        {"64b9b731d5f47c4bf815ec9821e31000fd011fa12afbad6b8dbe61a08d38f386", "utc", false},
	"Time.Local":      {"cca42656fc1d3b5eeff57a09750ccacd27f6d60f625efdb4ae376a5fcbff0af1", "loc", false},
	"Unix":            {"da80587b1621ba59ccb4b5d149568846b2d4d6b719ee07cfc4f18fac381ded2f", "fromUnix", false},
	"UnixMilli":       {"470cf4926113a4322e3bfdb19e6572c12f71b097bd1e2f88e52b974e3286d222", "fromMilli", false},
	"Time.In":         {"d6b36081fa4e168a68ec10660386a3a220fdde6b938566e83bb3f8512ad3d57e", "inZone", true},
	"Time.Date":       {"138a4a528f57e9cfa514d253c378d3146498b4f16067a490c46c4502c666f0c4", "date", true},
	"Time.Year":       {"f2362a5faf23a1ee04f96a0f1f2cfec3ba740dd5e6a9bfa4307711817c5a8705", "year", true},
	"Time.Month":      {"7a643451bfeedd1b737403b66a0fe35ec5d43974de79ca0ebc994ffd0989ad28", "month", true},
	"Time.Day":        {"3dfe0b72dff6f397c54c62c608104b9fcf64fe95df00e303f96ab0e3c129f618", "day", true},
	"Time.YearDay":    {"7fd771c3798aa9d86884e027aeaff39b94d95e5975aa3bc78c58594a5f88ef9a", "yearDay", true},
	"Time.Weekday":    {"ff2d9bf0734694a71a634a2bb49217dec398fa0ddf46bf0b215a2eaf9dd67989", "weekday", true},
	"Time.Clock":      {"17b7c654d3cba0a64bb1177fe670bd2c7d3848a57913db66bf1a0df13dfefe82", "clock", true},
	"Time.Hour":       {"27232d786c963392a79752863e6f52e3f778b7d8710c33bc0cd4483f206bd3d8", "hour", true},
	"Time.Minute":     {"a9192b788ace096bfb13feb90d904049d126a927b4631686e338447a050896f9", "minute", true},
	"Time.Second":     {"38fba524c2e7b51495c376dfd253db073ad62aee9b3ebeee3c0cd227d3dba51a", "secondOf", true},
	"Time.AddDate":    {"cdec0f5ed2b9214d03009c56614a09c417c27f662ad0a34090fd264a7b6915ee", "addDate", true},
	"Date":            {"b58368656ed7f4d8ac0d8409336e83276957edafd6c9d155ecfa3d97629477a2", "makeDate", true},
}

// CalendarDefinitions returns the definitions that are about days and dates only,
// in Lean's namespace name. Lean can compute with them.
func CalendarDefinitions(name string) string {
	_, wrap, _ := strings.Cut(timeDefinitions, "\ndef wrap64 ")
	wrap, _, _ = strings.Cut(wrap, "\n")
	_, calendar, _ := strings.Cut(dateDefinitions, "\nnamespace Vergo.Time\n")
	calendar, _, _ = strings.Cut(calendar, "\n/-- The seconds since 1970, ")
	return "namespace " + name + "\ndef wrap64 " + wrap + "\n" + strings.ReplaceAll(calendar, "hide (", "(") + "\nend " + name + "\n"
}

// TimeDefinitions returns the short definitions for the Lean structure that models
// a time.Time, with those that use the calendar if dates is set.
func TimeDefinitions(structure string, dates bool) string {
	definitions := timeDefinitions
	if dates {
		definitions += dateDefinitions
	}
	return strings.ReplaceAll(definitions, "TIME", structure)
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
	if !ok || p.Bits != 64 || !slices.Equal(r.Fields, []Field{{Name: "wall", Type: "uint64"}, {Name: "ext", Type: "int64"}, {Name: "loc", Type: locationWord}}) {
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

// usesDates reports whether p, or a function that it calls, has a short definition
// that uses the calendar.
func (p *Program) usesDates() bool {
	return p.Shortened() && shortTimes[p.Function].date || slices.ContainsFunc(p.Callees, (*Program).usesDates)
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
