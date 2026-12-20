package fenced

import (
	"math/big"
	"testing"

	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/mbt"
)

// Bind a decision to the selected packet in the pre-state. A competing
// packet or a rejection from an earlier step cannot witness this delivery.
func deliveredWrite(before, after itf.State) (token, fence int, ok bool) {
	if after.Action != "deliver" {
		return 0, 0, false
	}
	pick, err := itf.DecodePicks[struct {
		ID int `quint:"id"`
	}](after.Picks)
	packets, valid := before.Vars["packets"].(itf.Set)
	if err != nil || pick.ID <= 0 || !valid {
		return 0, 0, false
	}
	type packet struct {
		ID   int `quint:"id"`
		Body struct {
			Kind, Src, To string
			Token         int
		}
	}
	for _, raw := range packets.Elements {
		p, err := itf.Decode[packet](raw)
		if err != nil {
			return 0, 0, false
		}
		if p.ID == pick.ID {
			if token != 0 || p.Body.Kind != "write" || p.Body.To != "resource" || p.Body.Token <= 0 {
				return 0, 0, false
			}
			token = p.Body.Token
		}
	}
	fence = count(before, "highWater")
	return token, fence, token > 0 && count(before, "high") == fence &&
		count(after, "high") == fence && count(after, "highWater") == fence
}

func equalAccepted(before, after itf.State) bool {
	token, fence, ok := deliveredWrite(before, after)
	return ok && token == fence &&
		count(after, "writes") == count(before, "writes")+1 &&
		count(after, "rejected") == count(before, "rejected")
}

func staleRejected(before, after itf.State) bool {
	token, fence, ok := deliveredWrite(before, after)
	return ok && token < fence &&
		count(after, "rejected") == count(before, "rejected")+1 &&
		count(after, "writes") == count(before, "writes")
}

func TestFencedWriteGates(t *testing.T) {
	// Isolate one decision so another delivery cannot satisfy either gate.
	tr, err := itf.ReadFile("verify/regressions/stale.itf.json")
	if err != nil {
		t.Fatal(err)
	}
	tr.States = tr.States[44:46]
	before, after := tr.States[0], tr.States[1]
	gates := campaign().Require
	check := func(decision string, equal, stale bool) {
		t.Helper()
		for _, tc := range []struct {
			name  string
			scope mbt.CoverageScope
			want  bool
		}{
			{"equal write accepted", mbt.Generated, equal},
			{"saved equal write", mbt.Saved, equal},
			{"old write rejected", mbt.Generated, stale},
			{"saved stale write", mbt.Saved, stale},
		} {
			gate := gates[tc.name]
			if gate.Scope != tc.scope || gate.Pred(tr) != tc.want {
				t.Errorf("%s: %q should match=%t in %s", decision, tc.name, tc.want, tc.scope)
			}
		}
	}
	check("stale rejection", false, true)

	// Keep the same rejection but raise the delivered token to the fence.
	// Change B's pending renewal into a competing older write.
	for _, s := range tr.States {
		for _, raw := range s.Vars["packets"].(itf.Set).Elements {
			body := raw.(map[string]any)["body"].(map[string]any)
			switch {
			case body["kind"] == "write":
				body["token"] = before.Vars["high"]
			case body["kind"] == "renew" && body["src"] == "b":
				body["kind"], body["to"] = "write", "resource"
			}
		}
	}
	check("equal rejection", false, false)
	before.Vars["rejected"] = after.Vars["rejected"]
	check("historical rejection", false, false)
	after.Vars["writes"] = big.NewInt(int64(count(before, "writes") + 1))
	check("equal acceptance", true, false)
	tr.States[1].Picks = itf.Picks{}
	check("missing packet ID", false, false)
}
