package lease

import (
	"testing"
	"time"
)

func TestCleanAcquireRenewWriteRelease(t *testing.T) {
	c := New()
	l1, ok := c.Acquire("n1", 50*time.Millisecond)
	if !ok || l1.Token != 1 {
		t.Fatalf("expected acquire n1 token 1, got (%+v, %v)", l1, ok)
	}
	if _, ok := c.Acquire("n2", 50*time.Millisecond); ok {
		t.Fatal("expected n2 acquire to fail while n1 lease is active")
	}
	if _, ok := c.Renew("n1", l1.Token, 50*time.Millisecond); !ok {
		t.Fatal("expected n1 renew to succeed")
	}
	if !c.Write(l1.Token, 42) {
		t.Fatal("expected n1 write to succeed")
	}
	if !c.Release("n1", l1.Token) {
		t.Fatal("expected n1 release to succeed")
	}
	l2, ok := c.Acquire("n2", 50*time.Millisecond)
	if !ok || l2.Token != 2 {
		t.Fatalf("expected acquire n2 token 2, got (%+v, %v)", l2, ok)
	}
	if !c.Write(l2.Token, 99) {
		t.Fatal("expected n2 write to succeed")
	}
	if c.Write(l1.Token, 7) {
		t.Fatal("expected stale token 1 write to be rejected")
	}
	st := c.Snapshot()
	if !st.HasActive || st.ActiveOwner != "n2" || st.ActiveToken != 2 || st.StoreValue != 99 || st.StoreMaxToken != 2 {
		t.Fatalf("unexpected state: %+v", st)
	}
}
