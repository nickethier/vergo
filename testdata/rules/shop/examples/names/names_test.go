package names

import (
	"fmt"
)

type Reflector interface{ GetUnknown() []byte }
type Meta struct{ r Reflector }

func HasUnknown(m Meta) bool          { return m.r != nil && len(m.r.GetUnknown()) > 0 }
func RuleExternalReflect(m Meta) bool { return !HasUnknown(m) }

func FormatDate(y, m, d int) string   { return fmt.Sprintf("%04d-%02d-%02d", y, m, d) }
func RuleFormatVerb(y, m, d int) bool { return len(FormatDate(y, m, d)) >= 10 }
