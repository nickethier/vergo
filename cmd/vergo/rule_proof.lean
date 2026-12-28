import Lean
import Contract
IMPORTS
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
-- grind can make a lemma that the kernel rejects. Checked at once, this is an
-- ordinary failure, and the next attempt starts.
set_option Elab.async false

/-- Run a proof attempt with its own time limit, and turn running out of time
into an ordinary failure so that the next attempt can start. -/
elab "attempt " t:tacticSeq : tactic => do
  let saved ← Lean.Elab.Tactic.saveState
  try
    Lean.withCurrHeartbeats <| Lean.tryCatchRuntimeEx
      (withTheReader Lean.Core.Context ({ · with maxHeartbeats := 300000 * 1000 })
        (Lean.Elab.Tactic.evalTactic t))
      (fun _ => throwError "attempt failed")
  catch e =>
    saved.restore
    throw e

OUTCOME
-- Each attempt has a smaller limit of its own.
set_option maxHeartbeats 1000000

theorem proved : Contract := by
  unfold Contract
  intros
  try simp only [DEFINITIONS]
ATTEMPTS  | fail "vergo: no automatic proof"
