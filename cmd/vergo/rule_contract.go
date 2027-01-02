package main

import (
	"strconv"

	"github.com/nickethier/vergo/internal/core"
)

// Requests belong to one attempt. Only the premises emitted for the
// successful attempt can become assumptions of a proof.
type ruleRestrictions struct {
	strings, slices, times, clock bool
}

type renderedContract struct {
	source  string
	emitted ruleRestrictions
}

func aboveLimit(maximum, limit string) bool {
	n, err := strconv.ParseUint(maximum, 10, 64)
	bound, parseErr := strconv.ParseUint(limit, 10, 64)
	return err == nil && parseErr == nil && n > bound
}

// bound is called as the domain emits a length premise. Never relax a
// smaller bound, such as the maximum length on a 32-bit platform.
func (want ruleRestrictions) bound(v core.RenderValue, emitted *ruleRestrictions) string {
	switch {
	case want.strings && v.GoType == "string" && aboveLimit(v.Max, longestString):
		emitted.strings = true
		return longestString
	case want.slices && isLongSlice(v) && aboveLimit(v.Max, longestSlice):
		emitted.slices = true
		return longestSlice
	}
	return v.Max
}

func (r *provedRule) recordRestrictions(used ruleRestrictions, assumptions map[string]string) {
	if used.strings {
		assumptions["string_length"] = shortStringsAssumption
	}
	if used.slices {
		assumptions["slice_length"] = shortSlicesAssumption
	}
	if used.times {
		assumptions["time_order"] = timeOrderAssumption
		r.Warnings = append(r.Warnings, checkWarning{"time_order", timeOrderWarning})
	}
	if used.clock {
		assumptions["steady_clock"] = steadyClockAssumption
	}
	r.Assumptions = assumptionLines(nil, assumptions)
}
