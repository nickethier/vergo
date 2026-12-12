package forward_test

import (
	"context"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"testing"
	"time"

	"github.com/nickethier/vergo/research/quint/fixtures/lease"
	"github.com/nickethier/vergo/research/quint/fixtures/transfer"
	"github.com/nickethier/vergo/research/quint/fixtures/workqueue"
	"github.com/nickethier/vergo/research/quint/tracks/qa-forward-mbt/itf"
	"github.com/nickethier/vergo/research/quint/tracks/qa-forward-mbt/mbt"
)

func trace(t *testing.T, spec, step string, want ...string) itf.Trace {
	t.Helper()
	ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
	defer cancel()
	path := filepath.Join(t.TempDir(), "trace.itf.json")
	start := time.Now()
	cmd := exec.CommandContext(ctx, "quint", "typecheck", spec)
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("%s: %v\n%s", cmd, err, out)
	}
	check := time.Since(start)
	start = time.Now()
	cmd = exec.CommandContext(ctx, "quint", "run", spec, "--step="+step, "--backend=rust", "--mbt", "--seed=1", "--max-steps="+strconv.Itoa(len(want)-1), "--verbosity=0", "--out-itf="+path)
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("%s: %v\n%s", cmd, err, out)
	}
	t.Logf("typecheck=%s simulation=%s", check.Round(time.Microsecond), time.Since(start).Round(time.Microsecond))
	file, err := os.Open(path)
	if err != nil {
		t.Fatal(err)
	}
	defer file.Close()
	tr, err := itf.Read(file)
	if err != nil {
		t.Fatal(err)
	}
	var got []string
	for _, state := range tr {
		got = append(got, state.Action)
	}
	if !slices.Equal(got, want) {
		t.Fatalf("trace actions: got %v, want %v", got, want)
	}
	return tr
}

func replay[S any](t *testing.T, tr itf.Trace, driver mbt.Driver[S], action, field string) {
	t.Helper()
	start := time.Now()
	err := mbt.Replay(tr, driver)
	t.Logf("replay=%s", time.Since(start).Round(time.Microsecond))
	if action == "" {
		if err != nil {
			t.Fatal(err)
		}
		return
	}
	var mismatch *mbt.Mismatch
	if !errors.As(err, &mismatch) || mismatch.Action != action || !strings.Contains(err.Error(), field+":") {
		t.Fatalf("wanted mismatch in %s at %s, got %v", field, action, err)
	}
	t.Log(err)
}

func TestTransfer(t *testing.T) {
	tr := trace(t, "transfer.qnt", "step", "init", "reserve", "contend", "abort", "reserve", "commit", "retry", "overflow")
	for _, tc := range []struct {
		name, action, field string
		variant             transfer.Variant
	}{
		{"clean", "", "", transfer.Clean},
		{"LockGapTOCTOU", "", "", transfer.MutantLockGapTOCTOU}, // Serial replay is blind to the unlocked window.
		{"DoubleCommit", "commit", "pending.a", transfer.MutantDoubleCommit},
		{"OverflowKernel", "overflow", "ok", transfer.MutantOverflowKernel},
	} {
		t.Run(tc.name, func(t *testing.T) { replay(t, tr, &transferDriver{variant: tc.variant}, tc.action, tc.field) })
	}
}

func TestLease(t *testing.T) {
	for _, tc := range []struct {
		name, step, action, field string
		variant                   lease.Variant
		path                      []string
	}{
		{"fencing", "fenceStep", "staleWrite", "storeValue", lease.MutantUnfencedWrite, []string{"init", "acquire", "renew", "release", "reacquire", "write", "staleWrite"}},
		{"expiry", "expiryStep", "expiredRenew", "ok", lease.MutantZombieRenew, []string{"init", "expire", "expiredRenew"}},
		{"wrongToken", "wrongTokenStep", "wrongRenew", "ok", lease.MutantZombieRenew, []string{"init", "acquire", "wrongRenew"}},
		{"release", "releaseStep", "staleRelease", "hasActive", lease.MutantBlindRelease, []string{"init", "acquire", "release", "reacquire", "staleRelease"}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			tr := trace(t, "lease.qnt", tc.step, tc.path...)
			t.Run("clean", func(t *testing.T) { replay(t, tr, &leaseDriver{variant: lease.Clean}, "", "") })
			t.Run("mutant", func(t *testing.T) { replay(t, tr, &leaseDriver{variant: tc.variant}, tc.action, tc.field) })
		})
	}
}

func TestWorkqueue(t *testing.T) {
	for _, tc := range []struct {
		name, action, field string
		variant             workqueue.Variant
	}{
		{"cancel", "cancelSubmit", "result", workqueue.MutantCancelLeak},
		{"drain", "closeDrain", "completed.queued", workqueue.MutantDropOnClose},
		{"retry", "concurrentRetry", "completed.retry", workqueue.MutantDuplicateOnRetry},
	} {
		t.Run(tc.name, func(t *testing.T) {
			tr := trace(t, "workqueue.qnt", tc.name+"Step", "init", "fill", tc.action)
			for _, v := range []workqueue.Variant{workqueue.Clean, tc.variant} {
				name, action, field := "clean", "", ""
				if v != workqueue.Clean {
					name, action, field = "mutant", tc.action, tc.field
				}
				t.Run(name, func(t *testing.T) {
					d := &queueDriver{variant: v}
					t.Cleanup(func() {
						if err := d.cleanup(); err != nil {
							t.Error(err)
						}
					})
					replay(t, tr, d, action, field)
				})
			}
		})
	}
}
