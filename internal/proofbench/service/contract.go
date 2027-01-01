// Package service holds the L8 differential experiment. Its reviewed Lean
// models are separate from logic v1 and confer no source proof or receipt.
package service

import "errors"

var ErrUnsupported = errors.New("outside reviewed shop semantics")

// Each feature owns one self-contained Lean file with theorem checked and
// #print axioms checked. The test driver inserts concrete equalities before
// the audit. Observe the helper as well as the original short-circuit rule.
type feature struct {
	rule, module string
	observations int
}

var features = [...]feature{
	{"RuleClosedNotEditable", "State", 9},
	{"RuleWithdrawNeverNegative", "Withdraw", 81},
	{"RuleSumEmpty", "Sum", 24},
	{"RuleContainsFirst", "Contains", 120},
}
