package main

import "testing"

func TestHarnessSwitchCombinations(t *testing.T) {
	cases := []struct {
		pause, acquire, fence bool
		value, verdict        string
	}{
		{false, false, true, "from A", "value intact"},
		{false, false, false, "from A", "value intact"},
		{false, true, true, "from B", "value intact"},
		{false, true, false, "from B", "value intact"},
		{true, false, true, "from A", "value intact"},
		{true, false, false, "from A", "value intact"},
		{true, true, true, "from B", "value intact"},
		{true, true, false, "from A", "corrupted"},
	}
	for _, edit := range []bool{false, true} {
		for _, tc := range cases {
			got, err := runLease(leaseSwitch{Pause: tc.pause, Acquire: tc.acquire, Fence: tc.fence, Edit: edit})
			if err != nil {
				t.Fatalf("edit=%v pause=%v acquire=%v fence=%v: %v", edit, tc.pause, tc.acquire, tc.fence, err)
			}
			if got.Value != tc.value || got.Verdict != tc.verdict {
				t.Fatalf("edit=%v pause=%v acquire=%v fence=%v: value %q verdict %q, want %q %q",
					edit, tc.pause, tc.acquire, tc.fence, got.Value, got.Verdict, tc.value, tc.verdict)
			}
			if got.Millis > 500 {
				t.Fatalf("run took %d ms", got.Millis)
			}
		}
	}
}
