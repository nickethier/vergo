package main

import "testing"

const schemeSource = `package pay

import (
	"net/url"
	"strings"
)

type Key int

const (
	NoKey Key = iota
	AnyKey
	OwnKey
)

func keyFor(scheme string) Key {
	switch scheme {
	case "https", "files":
		return OwnKey
	case "http":
		return NoKey
	}
	return AnyKey
}

// split returns the host of an address and the key for it.
func split(addr string) (string, Key) {
	if strings.HasPrefix(addr, "file:") || strings.HasPrefix(addr, "files:") {
		kind, path, _ := strings.Cut(addr, ":")
		return strings.TrimLeft(path, "/"), keyFor(kind)
	}
	if !strings.Contains(addr, "://") {
		return addr, AnyKey
	}
	u, err := url.Parse(addr)
	if err != nil {
		return addr, AnyKey
	}
	return u.Host, keyFor(u.Scheme)
}

func KeyFor(addr string) Key {
	_, k := split(addr)
	return k
}

func HostOf(raw string) string {
	u, err := url.Parse(raw)
	if err != nil {
		return ""
	}
	return u.Host
}

func SchemeOf(raw string) string {
	u, err := url.Parse(raw)
	if err != nil {
		return ""
	}
	return u.Scheme
}

func Valid(raw string) bool {
	_, err := url.Parse(raw)
	return err == nil
}
`

const schemeTests = `package pay

func RuleSecureKeyNoLimit(host string) bool {
	return !Valid("https://"+host) || KeyFor("https://"+host) == OwnKey && KeyFor("http://"+host) == NoKey
}

// Neither scheme limits the colons in a host.
func RuleSameHostNoLimit(host string) bool {
	return HostOf("ftp://"+host) == HostOf("db://"+host) && (SchemeOf("db://"+host) == "db" || !Valid("ftp://"+host))
}
`

// Each of these is true for most texts.
const falseSchemeTests = `package pay

// False for a:1:2, which is no host for http.
func RuleFalseOtherScheme(host string) bool { return HostOf("ftp://"+host) == HostOf("http://"+host) }
func RuleFalsePort(host string) bool        { return !Valid("db://"+host) || Valid("https://"+host) }

// The scheme is in lower case.
func RuleFalseUpper(host string) bool { return !Valid("HTTP://"+host) || SchemeOf("HTTP://"+host) == "HTTP" }
`

const falsePrefixTests = `package pay

// False for a.
func RuleFalseNoSlashes(host string) bool { return HostOf("http:"+host) == HostOf("https://"+host) }

// False for %.
func RuleFalseUnguarded(host string) bool { return SchemeOf("https://"+host) == "https" }
`

func TestSchemeRules(t *testing.T) { proveRules(t, schemeSource, schemeTests, 2) }

func TestFalseSchemeRules(t *testing.T) { proveRules(t, schemeSource, falseSchemeTests, 3) }

func TestFalsePrefixRules(t *testing.T) { proveRules(t, schemeSource, falsePrefixTests, 2) }

func TestJoinsScheme(t *testing.T) {
	for model, want := range map[string]bool{
		"(([102, 116, 112, 58, 47, 47] : List (BitVec 8)) ++ host)": true, // ftp://
		"(([97, 58] : List (BitVec 8)) ++ host)":                    true,
		"(([58, 47, 47] : List (BitVec 8)) ++ host)":                false,
		"(([70, 84, 80, 58] : List (BitVec 8)) ++ host)":            false, // FTP:
		"(([102, 116, 112] : List (BitVec 8)) ++ host)":             false,
		"(host = ([102, 116, 112, 58] : List (BitVec 8)))":          false,
	} {
		if joinsScheme(model) != want {
			t.Errorf("%s: %v", model, !want)
		}
	}
}
