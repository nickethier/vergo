// Package audit observes the two-grant recovery scenario. Only one grant
// and one write are sent per (client, token) pair. A retrying transport
// would need an independent transmission ID for each send.
package audit

import (
	"fmt"
	"slices"
	"sync"

	"github.com/nickethier/vergo/pkg/trace"
)

// Log assigns local sequence numbers without imposing a cross-node order.
// Its zero value starts in the first issuer incarnation.
type Log struct {
	mu          sync.Mutex
	incarnation int
	seq         map[string]int
	events      []trace.CausalEvent
}

type lease struct {
	Who   string
	Token uint64
}

func (l *Log) record(node, send, receive, tag string, value any) {
	l.mu.Lock()
	defer l.mu.Unlock()
	if l.seq == nil {
		l.seq = make(map[string]int)
	}
	if node == "issuer" {
		if tag == "Restart" {
			l.incarnation++
		}
		node = fmt.Sprintf("issuer-%d", l.incarnation)
	}
	l.seq[node]++
	l.events = append(l.events, trace.CausalEvent{
		Node: node, Seq: l.seq[node], Send: send, Receive: receive,
		Event: trace.Event{Tag: tag, Value: value},
	})
}

// Grant records an issuer publishing a lease to a client.
func (l *Log) Grant(who string, token uint64) {
	l.record("issuer", fmt.Sprintf("grant/%s/%d", who, token), "", "Grant", lease{who, token})
}

// Restart begins the second issuer incarnation.
func (l *Log) Restart() {
	l.record("issuer", "", "", "Restart", nil)
}

// Learn records a client receiving a grant.
func (l *Log) Learn(who string, token uint64) {
	l.record(who, "", fmt.Sprintf("grant/%s/%d", who, token), "Learn", lease{who, token})
}

// Write records a client sending an operation to the resource.
func (l *Log) Write(who string, token uint64) {
	l.record(who, fmt.Sprintf("write/%s/%d", who, token), "", "Write", lease{who, token})
}

// Apply records the resource's actual decision on receipt of a write.
func (l *Log) Apply(who string, token uint64, accepted bool) {
	tag := "Reject"
	if accepted {
		tag = "Accept"
	}
	l.record("resource", "", fmt.Sprintf("write/%s/%d", who, token), tag, lease{who, token})
}

// Events returns a snapshot. Join all producers before checking it.
func (l *Log) Events() []trace.CausalEvent {
	l.mu.Lock()
	defer l.mu.Unlock()
	return slices.Clone(l.events)
}

// Config declares expected endpoints and lengths independently of capture.
// The harness observes a single issuer restart after publishing the first grant.
func (l *Log) Config() trace.MonitorConfig {
	return trace.MonitorConfig{
		Spec: "audit/monitor.qnt", Module: "monitor",
		Exhaustive: true, MaxOrders: 64,
		FinalSeq: map[string]int{"issuer-0": 1, "issuer-1": 2, "a": 2, "b": 2, "resource": 2},
		Dependencies: []trace.Dependency{{
			Before: trace.EventRef{Node: "issuer-0", Seq: 1},
			After:  trace.EventRef{Node: "issuer-1", Seq: 1},
		}},
	}
}
