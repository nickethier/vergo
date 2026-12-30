package main

import "testing"

// The example code is in testdata/rules/shop/registry.go.
const registrySource = `package shop

import (
	"context"
	"log/slog"
)

type quiet struct{}

func (q *quiet) Enabled(context.Context, slog.Level) bool  { return false }
func (q *quiet) Handle(context.Context, slog.Record) error { return nil }
func (q *quiet) WithAttrs([]slog.Attr) slog.Handler        { return q }
func (q *quiet) WithGroup(string) slog.Handler             { return q }

type Registry struct {
	prefix string
	limit  int
	log    *slog.Logger
}

func New() *Registry { return &Registry{limit: 10, log: slog.New(&quiet{})} }

func (r *Registry) Variable(prefix, key string) string {
	r.log.Info("variable", "key", key)
	r.prefix = prefix + "_"
	return r.prefix + key
}

func (r *Registry) SetLimit(v any) {
	if n, ok := whole[int](v); ok {
		r.limit = n
		return
	}
	r.log.Error("no number", "value", v)
}

func whole[T int | int64](v any) (T, bool) {
	switch x := v.(type) {
	case T:
		return x, true
	case int32:
		return T(x), true
	case bool:
		if x {
			return 1, true
		}
		return 0, true
	}
	return 0, false
}

type Step struct {
	write bool
	key   string
	steps []Step
}

func Write(key string) Step    { return Step{key: key, write: true} }
func Read(key string) Step     { return Step{key: key} }
func Group(steps ...Step) Step { return Step{steps: steps} }

func (s Step) Writes() bool {
	if s.write {
		return true
	}
	for _, t := range s.steps {
		if t.Writes() {
			return true
		}
	}
	return false
}

type loud struct{ *quiet }

func (loud) Enabled(context.Context, slog.Level) bool { return true }
`

const registryRules = `package shop

import (
	"log/slog"
	"strings"
)

func RuleVariable(prefix, key string) bool {
	return strings.HasPrefix(New().Variable(prefix, key), prefix+"_")
}
func RuleLimit(n int, m int32) bool {
	a, b := New(), New()
	a.SetLimit(n)
	b.SetLimit(m)
	return a.limit == n && int64(b.limit) == int64(m)
}
func RuleNoLimit(s string) bool {
	r := New()
	r.SetLimit(s)
	return r.limit == 10
}
func RuleGroup(key string, first bool) bool {
	s := Read(key)
	if first {
		s = Write(key)
	}
	return Group(Read("a"), Group(s)).Writes() == first
}
func RuleFalseGroup(key string) bool { return Group(Read("a"), Group(Write(key))).Writes() == (key != "x") }
func RuleFalseLimit(on bool) bool {
	r := New()
	r.SetLimit(on)
	return r.limit == 1
}
func RuleLoud(n int) bool {
	r := New()
	r.log = slog.New(loud{&quiet{}})
	r.SetLimit(n)
	r.SetLimit("x")
	return r.limit == n
}
`

func TestRegistryRules(t *testing.T) { proveShopRules(t, registrySource, registryRules, 7, "RuleLoud") }
