package main

import "testing"

const keySource = `package keys

import (
	"errors"
	"strings"
)

var errKey = errors.New("bad key")

func Build(kind, id string) string { return kind + "/" + id }

func Parse(key string) (kind, id string, err error) {
	i := strings.IndexByte(key, '/')
	if i <= 0 || i == len(key)-1 {
		return "", "", errKey
	}
	return key[:i], key[i+1:], nil
}

type Ref struct{ Region, Kind, ID string }

func (r Ref) String() string { return r.Region + "/" + r.Kind + "/" + r.ID }

func ParseRef(s string) (Ref, error) {
	region, rest, ok := strings.Cut(s, "/")
	if !ok || region == "" {
		return Ref{}, errKey
	}
	kind, id, ok := strings.Cut(rest, "/")
	if !ok || kind == "" || id == "" {
		return Ref{}, errKey
	}
	return Ref{region, kind, id}, nil
}

// Nibbles writes two bytes with four letters.
func Nibbles(b [2]byte) string {
	const letters = "0123456789abcdef"
	return string([]byte{letters[b[0]>>4], letters[b[0]&15], letters[b[1]>>4], letters[b[1]&15]})
}
`

const keyTests = `package keys

import "strings"

func plain(kind string) bool { return kind != "" && !strings.Contains(kind, "/") }

func RuleBack(kind, id string) bool {
	k, i, err := Parse(Build(kind, id))
	return !plain(kind) || id == "" || err == nil && k == kind && i == id
}

func RuleRebuilt(key string) bool {
	k, i, err := Parse(key)
	return err != nil || Build(k, i) == key
}

func RuleNoSlash(key string) bool {
	_, _, err := Parse(key)
	return strings.Contains(key, "/") || err != nil
}

func RuleRefBack(r Ref) bool {
	got, err := ParseRef(r.String())
	return !plain(r.Region) || !plain(r.Kind) || r.ID == "" || err == nil && got == r
}

func RuleRefWithoutKind(region, id string) bool {
	_, err := ParseRef(Ref{region, "", id}.String())
	return strings.Contains(region, "/") || err != nil
}

func RuleWordBack(b [2]byte) bool {
	kind, id, err := Parse(Build("word", Nibbles(b)))
	return err == nil && kind == "word" && id == Nibbles(b)
}

func RuleFalseBack(kind, id string) bool {
	k, _, err := Parse(Build(kind, id))
	return kind == "" || id == "" || err == nil && k == kind
}

func RuleFalseID(key string) bool {
	_, id, err := Parse(key)
	return err != nil || !strings.Contains(id, "/")
}
`

// Rules that build a key from its parts and read it back.
func TestKeyRules(t *testing.T) {
	proveRules(t, keySource, keyTests, 8)
}
