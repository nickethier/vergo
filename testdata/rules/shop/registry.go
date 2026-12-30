package shop

import (
	"context"
	"log/slog"
	"strconv"
)

// Registry finds the values of an application, as configuration libraries do.
type Registry struct {
	prefix string
	limit  int
	log    *slog.Logger
}

// quietLog is a log handler that throws every message away.
type quietLog struct{}

func (q *quietLog) Enabled(context.Context, slog.Level) bool  { return false }
func (q *quietLog) Handle(context.Context, slog.Record) error { return nil }
func (q *quietLog) WithAttrs([]slog.Attr) slog.Handler        { return q }
func (q *quietLog) WithGroup(string) slog.Handler             { return q }

func NewRegistry() *Registry {
	return &Registry{limit: 10, log: slog.New(&quietLog{})}
}

func (s *Registry) SetPrefix(prefix string) {
	if prefix == "" {
		s.log.Warn("no prefix")
		return
	}
	s.prefix = prefix
}

// Variable is the environment variable for key.
func (s *Registry) Variable(key string) string {
	if s.prefix == "" {
		return key
	}
	s.log.Debug("with prefix", "key", key)
	return s.prefix + "_" + key
}

// SetLimit takes a number, a text or a Boolean.
func (s *Registry) SetLimit(v any) {
	n, err := toWhole(v, strconv.Atoi)
	if err != nil {
		s.log.Error(err.Error())
		return
	}
	s.limit = n
}

func toWhole[T int | int64](v any, parse func(string) (T, error)) (T, error) {
	switch x := v.(type) {
	case T:
		return x, nil
	case int32:
		return T(x), nil
	case bool:
		if x {
			return 1, nil
		}
		return 0, nil
	case string:
		return parse(x)
	}
	return 0, nil
}

// Step is a read or a write, or a list of other steps.
type Step struct {
	write bool
	key   string
	steps []Step
}

func Read(key string) Step     { return Step{key: key} }
func Write(key string) Step    { return Step{key: key, write: true} }
func Group(steps ...Step) Step { return Step{steps: steps} }

// Writes reports whether s or a step in it writes.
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
