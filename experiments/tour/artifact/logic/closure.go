package logic

import (
	"bytes"
	"fmt"
	"slices"
)

// Origin names a site in the current semantic program. It is meaningful
// only alongside the program and source manifest held by the caller.
type Origin struct {
	Program string
	Site    string
}

// Located associates one occurrence of a claim with its source site.
type Located struct {
	Claim  *Obligation
	Origin Origin
}

// Closure indexes a dependency-first sequence of claims at one target width.
// It checks structural closure only. Determining the complete set of roots
// and discharging each claim remain the caller's responsibility.
type Closure struct {
	claims  map[ID]*Obligation
	origins map[ID][]Origin
}

// NewClosure requires dependencies before their users, ruling out cycles.
// Repeated claims retain each occurrence for diagnostics.
func NewClosure(entries []Located) (*Closure, error) {
	if len(entries) == 0 {
		return nil, fmt.Errorf("empty closure")
	}
	if len(entries) > MaxItems {
		return nil, ErrLimit
	}
	c := &Closure{claims: make(map[ID]*Obligation), origins: make(map[ID][]Origin)}
	var width uint8
	budget := MaxBytes
	for i, e := range entries {
		o := e.Claim
		if o == nil || len(o.wire) == 0 || e.Origin.Program == "" || e.Origin.Site == "" {
			return nil, fmt.Errorf("entry %d lacks a claim or provenance", i)
		}
		if i == 0 {
			width = o.spec.Width
		}
		if o.spec.Width != width {
			return nil, fmt.Errorf("entry %d mixes target widths", i)
		}
		budget -= len(o.wire)
		if budget < 0 {
			return nil, ErrLimit
		}
		id := o.ID()
		if prev := c.claims[id]; prev != nil {
			if !bytes.Equal(prev.wire, o.wire) {
				return nil, fmt.Errorf("conflicting content for %x", id)
			}
		} else {
			for _, dep := range o.spec.Dependencies {
				if c.claims[dep] == nil {
					return nil, fmt.Errorf("entry %d requires earlier dependency %x", i, dep)
				}
			}
			// Own the header too. A caller can overwrite a pointed-to Go value.
			copyOfClaim := *o
			c.claims[id] = &copyOfClaim
		}
		c.origins[id] = append(c.origins[id], e.Origin)
	}
	return c, nil
}

// Lookup returns the claim and all its source sites, or nil values if absent.
func (c *Closure) Lookup(id ID) (*Obligation, []Origin) {
	o := c.claims[id]
	if o == nil {
		return nil, nil
	}
	result := *o
	return &result, slices.Clone(c.origins[id])
}
