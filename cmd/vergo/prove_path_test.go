package main

import "testing"

const pathSource = `package pay

import (
	"path"
	"path/filepath"
)

func Safe(p string) string     { return path.Clean("/" + p) }
func SafeFile(p string) string { return filepath.Clean("/" + p) }
func Clean(p string) string    { return path.Clean(p) }

// File leaves the special names out.
func File(name string) string {
	if name == "" || name[0] == '.' {
		return "/none"
	}
	return Safe(name)
}
`

const pathTests = `package pay

import "strings"

func RuleRoot(p string) bool      { return strings.HasPrefix(Safe(p), "/") }
func RuleFirst(p string) bool     { return Safe(p)[0] == '/' }
func RuleNoParent(p string) bool  { return !strings.Contains(Safe(p)+"/", "/../") }
func RuleNoDot(p string) bool     { return !strings.Contains(Safe(p)+"/", "/./") }
func RuleOneSlash(p string) bool  { return !strings.Contains(Safe(p), "//") }
func RuleLength(p string) bool    { return len(Safe(p)) <= len(p)+1 }
func RuleNotEmpty(p string) bool  { return Clean(p) != "" }
func RuleEmpty(p string) bool     { return p != "" || Clean(p) == "." }
func RuleCleanLength(p string) bool { return len(Clean(p)) <= max(len(p), 1) }
func RuleRooted(p string) bool    { return p == "" || p[0] != '/' || Clean(p)[0] == '/' }
func RuleRootedParent(p string) bool {
	return !strings.HasPrefix(p, "/") || !strings.Contains(Clean(p), "/../")
}
`

const otherPathTests = `package pay

import "strings"

func RuleFileRoot(p string) bool     { return strings.HasPrefix(SafeFile(p), "/") }
func RuleFileNoParent(p string) bool { return !strings.Contains(SafeFile(p)+"/", "/../") }
func RuleFileOneSlash(p string) bool { return !strings.Contains(SafeFile(p), "//") }
func RuleNameNoLimit(name string) bool      { return strings.HasPrefix(File(name), "/") }

// Only some paths break these rules, such as "a..b", "/", "abc/d" and "a/../..".
func RuleFalseTwoDots(p string) bool { return !strings.Contains(Safe(p), "..") }
func RuleFalseLonger(p string) bool  { return len(p) == 0 || len(Safe(p)) > 1 }
func RuleFalseShorter(p string) bool { return len(Safe(p)) <= len(p) || p != "abc/d" }
func RuleFalseNoEnd(p string) bool   { return !strings.HasSuffix(Safe(p), "/") }
func RuleFalseRelative(p string) bool {
	return !strings.Contains(Clean(p)+"/", "../") || strings.HasPrefix(p, "..")
}
func RuleFalseFileDot(p string) bool { return !strings.Contains(SafeFile(p), "/.") }
`

// Vergo proves once what path.Clean and filepath.Clean return, and then that the
// function in the model of each rule does the same.
func TestPathRules(t *testing.T) { proveRules(t, pathSource, pathTests, 11) }

// A separate test, because all rules together take too long on a busy runner.
func TestOtherPathRules(t *testing.T) { proveRules(t, pathSource, otherPathTests, 10) }
