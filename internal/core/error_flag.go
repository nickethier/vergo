package core

import (
	"go/token"
	"go/types"

	"golang.org/x/tools/go/ssa"
)

// Erased operations have no residual call in the IR. Retain their source
// assumptions even for discarded results and after JSON replay. These flags
// can add obligations only. Source correspondence requires fresh extraction.
type erasedOperations uint32

const (
	erasedItoa erasedOperations = 1 << iota
	erasedNew
	erasedConcat
	erasedErrorf
	erasedVariable
	erasedTable
	erasedSearch
	erasedNumError
	erasedTextSearch
	erasedSprintf
	erasedFormat
	erasedOutside
	erasedLocks
	erasedHandover
	erasedMapClone    // not translated, see cloneTrust
	erasedPrinting    // see printingTrust
	erasedReadAll     // not translated, see readAllTrust
	erasedPadding     // see PaddedText
	erasedReadLimited // see readLimitedTrust
	erasedReadStruct  // see readStructTrust
	erasedSets        // not translated, see setTrust
	erasedCompare     // not translated, see compareTrust
	erasedLog         // not translated, see logTrust
	erasedDigest      // see DigestText
	erasedErrorText   // see ErrorText
	erasedSlices      // other bodies, see slice_sources.go
	erasedContexts    // see contextsText
)

// Model only whether an error result is non-nil. No inspection, equality
// between errors, or conversion to a concrete Go error is supported.
const errorFlag = "error.nonNil"

// IsErrorFlag reports whether a result type records only a non-nil error.
func IsErrorFlag(t string) bool { return t == errorFlag }

func isError(t types.Type) bool { return types.Unalias(t) == errorType }

var errorType = types.Universe.Lookup("error").Type()

func stringConcat(v *ssa.BinOp) bool {
	return v.Op == token.ADD && types.Identical(v.Type(), types.Typ[types.String])
}

// A message operand must be an ordinary lowered value or part of a
// discarded string computation. SSA definitions precede uses on this path.
func (l *lowering) messageInput(env bindings, v ssa.Value) bool {
	return l.messages[v] || l.value(env, v) != nil
}

// Only discard a string if every use discards its contents. The SSA walk
// still visits each operand and records its checks in instruction order.
// Follow only concatenations, so even a loop-carried phi stops the search.
// Cache shared suffixes (e.g. repeated s += s) once per lowering.
func (l *lowering) messageOnly(v ssa.Value) bool {
	if b, ok := l.messages[v]; ok {
		return b
	}
	if l.messages == nil {
		l.messages = make(map[ssa.Value]bool)
	}
	l.messages[v] = false
	refs := v.Referrers()
	if refs == nil {
		return false
	}
	for _, use := range *refs {
		switch x := use.(type) {
		case *ssa.Call:
			format := l.formats(x) != nil && printedMessage(x) == v
			if l.errorTexts() && (standardCall(x, "errors", "New") || errorConstructor(x.Call.StaticCallee())) {
				return false // The model has the message.
			}
			if !standardCall(x, "errors", "New") && !format {
				return false
			}
		case *ssa.Store:
			if !l.errorStructs[x] {
				return false
			}
		case *ssa.MakeInterface:
			c := l.formats(x)
			if c == nil && !panicOnly(x) || c != nil && l.errorTexts() && errorConstructor(c.Call.StaticCallee()) {
				return false
			}
		case *ssa.BinOp:
			if !stringConcat(x) || !l.messageOnly(x) {
				return false
			}
		default:
			return false
		}
	}
	l.messages[v] = true
	return true
}

// eraseErrorCall removes a total call that only builds an error message, or
// replaces errors.New by its non-nil flag. The assumption is recorded first.
func (l *lowering) eraseErrorCall(env bindings, c *ssa.Call) bool {
	switch {
	case standardCall(c, "strconv", "Itoa") && l.value(env, c.Call.Args[0]) != nil && l.messageOnly(c):
		l.p.Erased |= erasedItoa
	case standardCall(c, "errors", "New") && l.messageInput(env, c.Call.Args[0]):
		l.p.Erased |= erasedNew
		env[c] = l.newError(l.value(env, c.Call.Args[0]))
		l.markMade(c, env[c])
	case errorConstructor(c.Call.StaticCallee()) && l.messageInput(env, c.Call.Args[0]):
		// errorfPart has already accepted the other arguments.
		l.p.Erased |= erasedErrorf
		if env[c] == nil { // errorStep has done it if the error can wrap another.
			env[c] = l.newError(nil)
		}
		l.markMade(c, env[c])
	case textConstructor(c.Call.StaticCallee()) && l.messageInput(env, c.Call.Args[0]) && l.messageOnly(c):
		l.p.Erased |= erasedSprintf
	case writesLog(c.Call.StaticCallee()) && !logMethod(c.Call.StaticCallee()):
		return l.eraseLog(env, c)
	default:
		return false
	}
	return true
}

// observable reports whether a result type is a scalar or an error flag.
// Error flags are results only. They never enter through an input or slot.
func observable(t string) bool { return scalarType(t) || t == errorFlag }

func standardCall(c *ssa.Call, pkg, name string) bool {
	f := c.Call.StaticCallee()
	return f != nil && f.Pkg != nil && f.Pkg.Pkg.Path() == pkg && f.Pkg.Func(name) == f && len(c.Call.Args) == 1
}
