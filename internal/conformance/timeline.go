package conformance

import (
	"fmt"
	"math/big"
	"strings"
	"unicode/utf8"

	"github.com/nickethier/vergo/pkg/itf"
)

// TimelineStep summarizes a replayed ITF state ending at the first mismatch.
// Step zero follows Reset. IDs are decimal strings to preserve Quint integers.
type TimelineStep struct {
	Step     int    `json:"step"`
	Action   string `json:"action"`
	Picks    string `json:"picks"`
	PacketID string `json:"packet_id,omitempty"`
	Mismatch bool   `json:"mismatch,omitempty"`
}

// MismatchTimeline shows only states the driver saw. The input may continue past the first
// mismatch, and #meta.index need not be the execution step.
func MismatchTimeline(tr *itf.Trace, last int) []TimelineStep {
	const window = 5
	var rows []TimelineStep

	for i := max(0, last-window+1); i <= last; i++ {
		s := tr.States[i]
		row := TimelineStep{
			Step: i, Action: timelineText(s.Action, 80), Picks: timelineText(s.Picks.String(), 240),
			Mismatch: i == last,
		}
		if i == 0 {
			row.Action = "reset"
		} else if s.Action == "deliver" || s.Action == "drop" || s.Action == "duplicate" {
			// Only these actions use id for a packet in Vergo's network models.
			v, _ := s.Picks.Raw("id")
			if n, ok := v.(*big.Int); ok && n.BitLen() <= 256 {
				row.PacketID = n.String()
			}
		}
		rows = append(rows, row)
	}
	return rows
}

func FormatTimeline(rows []TimelineStep) string {
	var text strings.Builder
	text.WriteString("Replay timeline")
	for _, row := range rows {
		fmt.Fprintf(&text, "\n  %d  %q", row.Step, row.Action)
		if row.PacketID != "" {
			fmt.Fprintf(&text, "  packet %s", row.PacketID)
		}
		fmt.Fprintf(&text, "  picks %s", row.Picks)
		if row.Mismatch {
			text.WriteString("  <-- mismatch")
		}
	}
	return text.String()
}

func timelineText(s string, limit int) string {
	if len(s) <= limit {
		return s
	}
	for !utf8.RuneStart(s[limit]) {
		limit--
	}
	return s[:limit] + "…"
}
