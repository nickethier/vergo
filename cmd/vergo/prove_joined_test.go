package main

import "testing"

const joinedSource = `package pay

type Site struct{ Host string; Port int }

func Join(a, b string) string            { return a + "." + b }
func (s Site) Mail(user string) string   { return user + "@" + s.Host }
func Archive(name string) string         { return "/backup/" + name + ".tar.gz" }
func Pair(a, b string) string            { return a + b }
`

const joinedTests = `package pay

import "strings"

func RuleEnds(a, b string) bool            { return strings.HasSuffix(Join(a, b), b) }
func RuleEndsWithDot(a, b string) bool     { return strings.HasSuffix(Join(a, b), "."+b) }
func RulePairEnds(a, b string) bool        { return strings.HasSuffix(Pair(a, b), b) }
func RuleMail(s Site, user string) bool    { return strings.HasSuffix(s.Mail(user), "@"+s.Host) }
func RuleArchive(name string) bool         { return strings.HasSuffix(Archive(name), ".gz") }
func RuleTrimEnd(a, b string) bool         { return strings.TrimSuffix(Join(a, b), "."+b) == a }
func RuleTrimStart(a, b string) bool       { return strings.TrimPrefix(Join(a, b), a+".") == b }
func RuleTrimArchive(name string) bool     { return strings.TrimSuffix(Archive(name), ".gz") == "/backup/"+name+".tar" }
func RuleBothEnds(a, b string) bool        { return strings.HasSuffix(strings.TrimPrefix(Join(a, b), a), b) }

func RuleFalseEnd(a, b string) bool        { return strings.HasSuffix(Join(a, b), a) }
func RuleFalseArchive(name string) bool    { return strings.HasSuffix(Archive(name), ".zip") }
func RuleFalseTrim(a string) bool          { return strings.TrimSuffix(a, ".gz") == a }
func RuleFalseTrimStart(a, b string) bool  { return strings.TrimPrefix(Join(a, b), a) == b }
`

// These rules need texts that Go can make: a+"."+b has a length that fits int.
func TestJoinedTextRules(t *testing.T) {
	proveRules(t, joinedSource, joinedTests, 13)
}
