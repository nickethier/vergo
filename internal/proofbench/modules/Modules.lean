import Lean

-- Measurement only. The generated sources and their compiled imports
-- come from one trusted baseline project, never from a user request.
open Lean
unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  stdout.putStrLn "READY"
  stdout.flush
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let name := line.trim
    let file := name ++ ".lean"
    let src ← IO.FS.readFile file
    let mod := if name == "Quick" then "Proof" else name
    let opts := Options.empty.setBool `warningAsError true
    let result ← Elab.runFrontend src opts (mod ++ ".lean") mod.toName
    stdout.putStrLn (if result.isSome then "PASS" else "FAIL")
    stdout.flush
