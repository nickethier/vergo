package transfer

import "testing"

func TestCleanReserveCommitAbort(t *testing.T) {
	l := New(10, 2)
	if !l.Reserve("r1", 4) {
		t.Fatal("expected r1 reserve to succeed")
	}
	if !l.Reserve("r1", 4) {
		t.Fatal("expected duplicate r1 reserve to be idempotent")
	}
	if !l.Reserve("r2", 6) {
		t.Fatal("expected r2 reserve to succeed")
	}
	if l.Reserve("r3", 1) {
		t.Fatal("expected r3 reserve to fail when pool A is fully reserved")
	}
	if !l.Abort("r2") {
		t.Fatal("expected r2 abort to succeed")
	}
	if !l.Commit("r1") {
		t.Fatal("expected r1 commit to succeed")
	}
	if l.Commit("r1") {
		t.Fatal("expected second r1 commit to return false")
	}
	st := l.Snapshot()
	if st.Pool != (Pool{A: 6, B: 6}) || st.Reserved != 0 || len(st.Pending) != 0 || !st.Committed["r1"] {
		t.Fatalf("unexpected state: %+v", st)
	}
}
