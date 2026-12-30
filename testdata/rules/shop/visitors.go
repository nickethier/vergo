package shop

import (
	"context"
	"sync"
)

type visitorKey string

// VisitorStore keeps what visitors have chosen.
type VisitorStore interface {
	Find(token string) (values map[string]any, found bool, err error)
}

// Visitors finds the visitor of a request and changes what is known about them.
type Visitors struct {
	Store VisitorStore
	key   visitorKey
}

type visitor struct {
	mu      sync.Mutex
	token   string
	values  map[string]any
	changed bool
}

func NewVisitors(store VisitorStore) *Visitors {
	return &Visitors{Store: store, key: "visitor"}
}

// Load adds the visitor with this token to the context. An unknown token is not
// used again.
func (vs *Visitors) Load(ctx context.Context, token string) (context.Context, error) {
	if _, ok := ctx.Value(vs.key).(*visitor); ok {
		return ctx, nil
	}
	values, found, err := vs.Store.Find(token)
	if err != nil {
		return nil, err
	}
	v := &visitor{values: map[string]any{}}
	if found {
		v.token = token
		for name, value := range values {
			v.values[name] = value
		}
	}
	return context.WithValue(ctx, vs.key, v), nil
}

func (vs *Visitors) from(ctx context.Context) *visitor {
	v, ok := ctx.Value(vs.key).(*visitor)
	if !ok {
		panic("no visitor in this context")
	}
	return v
}

func (vs *Visitors) Put(ctx context.Context, name string, value any) {
	v := vs.from(ctx)
	v.mu.Lock()
	defer v.mu.Unlock()
	v.values[name] = value
	v.changed = true
}

func (vs *Visitors) Text(ctx context.Context, name string) string {
	v := vs.from(ctx)
	v.mu.Lock()
	defer v.mu.Unlock()
	s, _ := v.values[name].(string)
	return s
}

func (vs *Visitors) Forget(ctx context.Context, name string) {
	v := vs.from(ctx)
	v.mu.Lock()
	defer v.mu.Unlock()
	if _, ok := v.values[name]; !ok {
		return
	}
	delete(v.values, name)
	v.changed = true
}

func (vs *Visitors) Changed(ctx context.Context) bool {
	v := vs.from(ctx)
	v.mu.Lock()
	defer v.mu.Unlock()
	return v.changed
}

func (vs *Visitors) Token(ctx context.Context) string { return vs.from(ctx).token }
