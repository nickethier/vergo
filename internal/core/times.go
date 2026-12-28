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
	"Time.Date":       {"7b06ab8f329b3aa3e84e1036406a8434783646ae8d558f5828b552c6d8b24120", "date", true},
	"Time.Year":       {"d8190ed49a70ff7d80a2c4df27b35984dde194b69ad0ae59f4bb8b2ae5563b37", "year", true},
	"Time.Month":      {"715a2015c65f6989c3b356690d9f107e389cb1fca6e351f7d766bff69ce09e46", "month", true},
	"Time.Day":        {"41f3e30de3c3c8ca22fc5a608bcfeda6ffd45a70217e4b5611c5b13919ca758b", "day", true},
	"Time.YearDay":    {"f9fd1f28dd2ce3907b8cba98dafb468fd8337da1dfdc993ffacc3e47d8c02e2c", "yearDay", true},
	"Time.Weekday":    {"e73914533ebb494b94c6c82c5daeceb05c10e4fb85b5209aae09382b8d4076bb", "weekday", true},
	"Time.Clock":      {"6737edca65149d5e38f7ee0d3423f9d17ce6517ff1e1203a9bc862d645aafe30", "clock", true},
	"Time.Hour":       {"86f09846d953e687caf014fb304fbee3908725a4ed3530a90296bc374a67ee25", "hour", true},
	"Time.Minute":     {"834e02249856f4e5a8012b350f81303ef6b797fdba60a9e3c11cc5ffdb619cf4", "minute", true},
	"Time.Second":     {"c1a9defeafb85205bf449b6671bd566f3d72f956f35e8ed37051664c5bcbd0d3", "secondOf", true},
	"Time.AddDate":    {"26ecbe35c6214f14686a771f47e8ae34b2cb43abd23d2a2bce53aaeb3b588af2", "addDate", true},
	"Date":            {"850fecac540f15a787873ddd46657cddce7f4d1380dfc42d9b7f474e9ae76f74", "makeDate", true},
}

// CalendarDefinitions returns the definitions that are about days and dates only,
// in Lean's namespace name. Lean can compute with them.
func CalendarDefinitions(name string) string {
	_, wrap, _ := strings.Cut(timeDefinitions, "\ndef wrap64 ")
	wrap, _, _ = strings.Cut(wrap, "\n")
	_, calendar, _ := strings.Cut(dateDefinitions, "\nnamespace Vergo.Time\n")
	calendar, _, _ = strings.Cut(calendar, "\n/-- Seconds since the first of these days. -/")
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
