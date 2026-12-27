// Package payment has a client that pays orders over HTTP, and the server that
// charges for them. The client tries again until it has an answer.
package payment

import (
	"context"
	"fmt"
	"io"
	"net/http"
	"strconv"
	"sync"
	"time"
)

// Server charges for orders. The zero value is ready to use.
type Server struct {
	mu      sync.Mutex
	paid    map[int]bool
	charges int
}

// ServeHTTP handles POST /ORDER. A repeated request gets the same answer, but
// it does not charge again.
func (s *Server) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	order, err := strconv.Atoi(r.URL.Path[1:])
	if err != nil || r.Method != http.MethodPost {
		http.Error(w, "expected POST /ORDER", http.StatusBadRequest)
		return
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if !s.paid[order] {
		if s.paid == nil {
			s.paid = make(map[int]bool)
		}
		s.paid[order] = true
		s.charges++
	}
	fmt.Fprint(w, order)
}

// Client pays orders.
type Client struct {
	HTTP  *http.Client
	URL   string        // of the server
	Pause time.Duration // before another try
}

// Pay returns when the server has confirmed the order, or when ctx ends.
func (c *Client) Pay(ctx context.Context, order int) error {
	for {
		if err := c.try(ctx, order); err == nil {
			return nil
		}
		select {
		case <-time.After(c.Pause):
		case <-ctx.Done():
			return ctx.Err()
		}
	}
}

func (c *Client) try(ctx context.Context, order int) error {
	req, err := http.NewRequestWithContext(ctx, http.MethodPost, fmt.Sprintf("%s/%d", c.URL, order), nil)
	if err != nil {
		return err
	}
	resp, err := c.HTTP.Do(req)
	if err != nil {
		return err
	}
	defer resp.Body.Close()
	if _, err := io.Copy(io.Discard, resp.Body); err != nil {
		return err
	}
	if resp.StatusCode != http.StatusOK {
		return fmt.Errorf("the server answered %s", resp.Status)
	}
	return nil
}
