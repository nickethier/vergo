import Lean

/- Private worker. Only the adapter's deterministic targets and closed proof
   script are admissible. There is no command or caller-supplied source API. -/
open Lean Meta Elab

namespace ScalarWorker

def term (src : String) (expected : Expr) : TermElabM Expr := do
  let .ok stx := Parser.runParserCategory (← getEnv) `term src | throwError "bad syntax"
  let e ← Term.elabTermEnsuringType stx (some expected)
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasMVar || e.hasFVar || e.hasLooseBVars || e.hasSorry || (← Core.getMessageLog).hasErrors then
    throwError "invalid term"
  return e

def prove (target script : String) : TermElabM String := do
  let base ← getEnv
  if base.contains `checked then throwError "contaminated base"
  let expected ← term target (mkSort .zero)
  let t ← IO.monoNanosNow
  let proof ← try term script expected catch _ => return "unknown"
  let u ← IO.monoNanosNow
  -- Include kernel-checked omega auxiliaries in the transitive audit.
  let decl := Declaration.thmDecl { name := `checked, type := expected, value := proof, levelParams := [] }
  let .ok env := (← getEnv).addDeclCore 0 decl none true | throwError "kernel rejected declaration"
  setEnv env
  let axioms ← collectAxioms `checked
  let audit := if axioms.isEmpty then "'checked' does not depend on any axioms"
    else "'checked' depends on axioms: [" ++ String.intercalate ", " (axioms.toList.map toString) ++ "]"
  return s!"checked\t{u-t}\t{(← IO.monoNanosNow)-u}\t{audit}"

def serve (env : Environment) (line : String) : IO String := do
  let [token, target, script] := line.trim.splitOn "\t" | return "invalid"
  let ctx : Core.Context := { options := Elab.async.set {} false, fileName := "<scalar>", fileMap := default, initHeartbeats := (← IO.getNumHeartbeats) }
  try
    let (result, _) ← ((prove target script).run'.run').toIO ctx {env := env}
    return token ++ "\t" ++ result
  catch _ =>
    return token ++ "\terror"
end ScalarWorker

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{module := `Lean}] {} (loadExts := true)
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  stdout.putStrLn "ready"
  stdout.flush
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let result ← ScalarWorker.serve env line
    stdout.putStrLn result
    stdout.flush
