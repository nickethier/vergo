package main

// Static explanations for the recorded outputs. Each entry names the variant
// on screen, what the output shows, and what it does not prove.
var guideExplanations = map[string]string{
	"stop0-trace|pause=yes|acquire=yes|fence=on|edit=orig":  "This run has A pausing, B acquiring, fencing on, and the original Accept. The delayed write from A is rejected, and storage stays from B. This is one schedule, not a proof.",
	"stop0-trace|pause=yes|acquire=yes|fence=on|edit=miss":  "This run has A pausing, B acquiring, fencing on, and the Accept edit. The schedule never issues token 4, so the edit does not change the result: the delayed write is rejected and storage stays from B. This is one schedule, not a proof.",
	"stop0-trace|pause=yes|acquire=yes|fence=off|edit=orig": "This run has A pausing, B acquiring, fencing off, and the original Accept. The tour swaps in a handler that accepts every write, so A's delayed write is stored and the value is corrupted. This is one schedule, not a proof.",
	"stop0-trace|pause=yes|acquire=yes|fence=off|edit=miss": "This run has A pausing, B acquiring, fencing off, and the Accept edit. Fencing is off, so the edit is not used. A's delayed write is stored and the value is corrupted. This is one schedule, not a proof.",
	"stop0-trace|pause=yes|acquire=no|fence=on|edit=orig":   "This run has A pausing, B not acquiring, fencing on, and the original Accept. B never writes. A's write is stored, and the value stays from A. This is one schedule, not a proof.",
	"stop0-trace|pause=yes|acquire=no|fence=on|edit=miss":   "This run has A pausing, B not acquiring, fencing on, and the Accept edit. The schedule never issues token 4, and B never writes. A's write is stored, and the value stays from A. This is one schedule, not a proof.",
	"stop0-trace|pause=yes|acquire=no|fence=off|edit=orig":  "This run has A pausing, B not acquiring, fencing off, and the original Accept. B never writes. A's write is stored, and the value stays from A. This is one schedule, not a proof.",
	"stop0-trace|pause=yes|acquire=no|fence=off|edit=miss":  "This run has A pausing, B not acquiring, fencing off, and the Accept edit. B never writes. A's write is stored, and the value stays from A. This is one schedule, not a proof.",
	"stop0-trace|pause=no|acquire=yes|fence=on|edit=orig":   "This run has A not pausing, B acquiring, fencing on, and the original Accept. A's write arrives before the lease expires and is accepted. B's later write is also accepted, and storage stays from B. This is one schedule, not a proof.",
	"stop0-trace|pause=no|acquire=yes|fence=on|edit=miss":   "This run has A not pausing, B acquiring, fencing on, and the Accept edit. The schedule never issues token 4, so the edit does not change the result. Storage stays from B. This is one schedule, not a proof.",
	"stop0-trace|pause=no|acquire=yes|fence=off|edit=orig":  "This run has A not pausing, B acquiring, fencing off, and the original Accept. Both writes are accepted, and storage stays from B. This is one schedule, not a proof.",
	"stop0-trace|pause=no|acquire=yes|fence=off|edit=miss":  "This run has A not pausing, B acquiring, fencing off, and the Accept edit. Both writes are accepted, and storage stays from B. This is one schedule, not a proof.",
	"stop0-trace|pause=no|acquire=no|fence=on|edit=orig":    "This run has A not pausing, B not acquiring, fencing on, and the original Accept. Only A writes, and storage stays from A. This is one schedule, not a proof.",
	"stop0-trace|pause=no|acquire=no|fence=on|edit=miss":    "This run has A not pausing, B not acquiring, fencing on, and the Accept edit. The schedule never issues token 4. Only A writes, and storage stays from A. This is one schedule, not a proof.",
	"stop0-trace|pause=no|acquire=no|fence=off|edit=orig":   "This run has A not pausing, B not acquiring, fencing off, and the original Accept. Only A writes, and storage stays from A. This is one schedule, not a proof.",
	"stop0-trace|pause=no|acquire=no|fence=off|edit=miss":   "This run has A not pausing, B not acquiring, fencing off, and the Accept edit. Only A writes, and storage stays from A. This is one schedule, not a proof.",

	"stop1-gotest|refund=wrap":  "This is the wrapping return. The recorded go test output is ok for example.com/refund. A passing go test is not a proof. The unit tests do not try the overflow case.",
	"stop1-gotest|refund=fixed": "This is the fixed return. The recorded go test output is the same ok line as the wrapping return. A passing go test is not a proof. The separate vergo verify result is what records the proof for this version.",

	"stop1-try|refund=wrap":  "This is the wrapping return. The recorded vergo try output shows RuleCanRefund broken for paid=1, refunded=1, amount=18446744073709551615. vergo try is sampling, not a proof.",
	"stop1-try|refund=fixed": "This is the fixed return. The recorded vergo verify output shows RuleCanRefund proved on linux/amd64. Vergo proved the rule for every modeled input.",

	"stop3-gotest|fn=accept|ver=orig": "This is the original Accept. The recorded go test output passed. A passing go test is not a proof. The recorded proof status for this version is model_proved, which means Lean checked the proof that the contract holds for every modeled input, against vergo's model of the Go code.",
	"stop3-gotest|fn=accept|ver=bug":  "This is the planted Accept bug. The recorded go test output failed: Accept(1, 0) = false, want true; Accept(1, 2) = true, want false; Accept(18446744073709551615, 9223372036854775807) = false, want true. The recorded proof status for this version is proof_error, which means Lean could not complete the proof.",
	"stop3-gotest|fn=accept|ver=miss": "This is the Accept edit missed by tests. The recorded go test output passed, with the same ok line as the original Accept. A passing go test is not a proof. The recorded proof status for this edit is proof_error, which means Lean could not complete the proof. That status does not by itself establish a counterexample.",
	"stop3-gotest|fn=next|ver=orig":   "This is the original Next. The recorded go test output passed. A passing go test is not a proof. The recorded proof status for this version is model_proved, which means Lean checked the proof that the contract holds for every modeled input, against vergo's model of the Go code.",
	"stop3-gotest|fn=next|ver=bug":    "This is the planted Next bug. The recorded go test output failed: Next(18446744073709551615) = 0, want 18446744073709551615. The recorded proof status for this version is proof_error, which means Lean could not complete the proof.",
	"stop3-gotest|fn=next|ver=miss":   "This is the Next edit missed by tests. The recorded go test output passed, with the same ok line as the original Next. A passing go test is not a proof. The recorded proof status for this edit is proof_error, which means Lean could not complete the proof. That status does not by itself establish a counterexample.",

	"stop3-proof|fn=accept|ver=bug":  "This is the planted Accept bug. The recorded vergo verify result is proof_error on both platforms. The diagnostic says a possible counterexample may satisfy the constraints. This diagnostic is not itself a confirmed counterexample. The recorded go test run failed on Accept(1, 0), Accept(1, 2), and Accept(18446744073709551615, 9223372036854775807). proof_error means Lean could not complete the proof.",
	"stop3-proof|fn=accept|ver=miss": "This is the Accept edit missed by tests. The recorded go test run passed. The recorded vergo verify result is proof_error. The diagnostic says a possible counterexample may satisfy the constraints. This diagnostic is not itself a confirmed counterexample. proof_error means Lean could not complete the proof.",

	"stop3-lean|fn=accept": "This is the Accept contract. The recorded Lean text says the implementation returns true exactly when the token is nonzero and at least high. Showing the contract does not by itself show that Lean checked a proof.",

	"stop5-reject|cert=damaged":                      "This is the damaged certificate. The live checker rejected it: rule 6 at step 0. The first step's operand was changed in a prepared copy. This shows the certificate steps do not prove the recorded obligation. The live checker does not re-derive that obligation from the Go source. Rejecting this certificate does not show that the recorded obligation is false.",
	"stop5-reject|cert=malformed:outside scope":      "This is the malformed case outside scope. The live checker rejected it: rule 1 at step 0. This shows the certificate steps do not prove the recorded obligation. The live checker does not re-derive that obligation from the Go source. Rejecting this certificate does not show that the recorded obligation is false.",
	"stop5-reject|cert=malformed:wrong hypothesis":   "This is the malformed case wrong hypothesis. The live checker rejected it: wrong final fact. This shows the certificate steps do not prove the recorded obligation. The live checker does not re-derive that obligation from the Go source. Rejecting this certificate does not show that the recorded obligation is false.",
	"stop5-reject|cert=malformed:node as hypothesis": "This is the malformed case node as hypothesis. The live checker rejected it: rule 1 at step 0. This shows the certificate steps do not prove the recorded obligation. The live checker does not re-derive that obligation from the Go source. Rejecting this certificate does not show that the recorded obligation is false.",
	"stop5-reject|cert=malformed:holds as equality":  "This is the malformed case holds as equality. The live checker rejected it: rule 3 at step 1. This shows the certificate steps do not prove the recorded obligation. The live checker does not re-derive that obligation from the Go source. Rejecting this certificate does not show that the recorded obligation is false.",
	"stop5-reject|cert=malformed:refl out of range":  "This is the malformed case refl out of range. The live checker rejected it: rule 2 at step 0. This shows the certificate steps do not prove the recorded obligation. The live checker does not re-derive that obligation from the Go source. Rejecting this certificate does not show that the recorded obligation is false.",
	"stop5-reject|cert=malformed:equality as holds":  "This is the malformed case equality as holds. The live checker rejected it: wrong final fact. This shows the certificate steps do not prove the recorded obligation. The live checker does not re-derive that obligation from the Go source. Rejecting this certificate does not show that the recorded obligation is false.",
}

func explainKey(id string, s tourState) string {
	switch id {
	case "stop0-trace":
		return id + "|pause=" + s.Pause + "|acquire=" + s.Acquire + "|fence=" + s.Fence + "|edit=" + s.Edit
	case "stop1-gotest", "stop1-try":
		return id + "|refund=" + s.Refund
	case "stop3-gotest", "stop3-proof":
		return id + "|fn=" + s.Fn + "|ver=" + s.Ver
	case "stop3-lean":
		return id + "|fn=" + s.Fn
	case "stop5-reject":
		return id + "|cert=" + s.Cert
	}
	return ""
}

func staticExplanation(id string, s tourState) (string, bool) {
	text, ok := guideExplanations[explainKey(id, s)]
	return text, ok
}

func pageExplainCases() []struct {
	ID    string
	State tourState
} {
	base := tourState{Refund: "wrap", Stage: "go", Fn: "accept", Ver: "orig", Res: "orig", Step: 12, Pause: "yes", Acquire: "yes", Fence: "on", Edit: "orig", Stop: "0"}
	var out []struct {
		ID    string
		State tourState
	}
	add := func(id string, s tourState) {
		out = append(out, struct {
			ID    string
			State tourState
		}{id, s})
	}
	for _, pause := range []string{"yes", "no"} {
		for _, acquire := range []string{"yes", "no"} {
			for _, fence := range []string{"on", "off"} {
				for _, edit := range []string{"orig", "miss"} {
					s := base
					s.Pause, s.Acquire, s.Fence, s.Edit = pause, acquire, fence, edit
					add("stop0-trace", s)
				}
			}
		}
	}
	for _, refund := range []string{"wrap", "fixed"} {
		s := base
		s.Refund = refund
		add("stop1-gotest", s)
		add("stop1-try", s)
	}
	for _, fn := range []string{"accept", "next"} {
		for _, ver := range []string{"orig", "bug", "miss"} {
			s := base
			s.Fn, s.Ver = fn, ver
			add("stop3-gotest", s)
			if fn == "accept" && ver != "orig" {
				add("stop3-proof", s)
			}
		}
	}
	s := base
	s.Fn = "accept"
	add("stop3-lean", s)
	for _, cert := range []string{"damaged", "malformed:outside scope", "malformed:wrong hypothesis", "malformed:node as hypothesis", "malformed:holds as equality", "malformed:refl out of range", "malformed:equality as holds"} {
		s := base
		s.Cert = cert
		add("stop5-reject", s)
	}
	return out
}
