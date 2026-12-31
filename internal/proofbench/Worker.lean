import Lean

/- Research worker. Only controlled scalar goals from the benchmark belong
   here. The process loads a base environment once, then discards each
   request's state (including any auxiliary declarations from bv_decide). -/
open Lean Meta Elab

namespace ProofBench

structure Node where
  op : String
  sort : String
  args : Array Nat
  value : String
  deriving FromJson

structure Goal where
  name : String
  inputs : Array String
  nodes : Array Node
  root : Nat
  deriving FromJson

structure Request where
  mode : String
  goal : Goal
  source : String
  deriving FromJson

structure Response where
  status : String
  build_ns : Nat := 0
  proof_ns : Nat := 0
  check_ns : Nat := 0
  detail : String := ""
  deriving ToJson

def width (s : String) : MetaM Nat := do
  match s with
  | "u8" => return 8
  | "u64" => return 64
  | _ => throwError "invalid word sort {s}"

def scalar (s : String) : MetaM Expr := do
  if s == "bool" then return mkConst ``Bool
  return mkApp (mkConst ``BitVec) (mkRawNatLit (← width s))

def buildNode (n : Node) (xs : Array Expr) (values : Array Expr) : MetaM Expr := do
  let args ← n.args.mapM fun i => do
    let some v := values[i]? | throwError "node not in scope"
    pure v
  let value := n.value
  if n.op != "arg" && n.op != "const" && !value.isEmpty then throwError "unexpected payload"
  match n.op, args.toList with
  | "arg", [] =>
    let some i := value.toNat? | throwError "invalid index"
    unless toString i == value do throwError "noncanonical index"
    let some v := xs[i]? | throwError "unknown argument"
    return v
  | "const", [] =>
    if n.sort == "bool" then
      if value == "true" then return mkConst ``Bool.true
      if value == "false" then return mkConst ``Bool.false
      throwError "invalid Boolean"
    let w ← width n.sort
    let some v := value.toNat? | throwError "invalid word"
    unless toString v == value do throwError "noncanonical word"
    if v ≥ 2^w then throwError "word out of range"
    return mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit w) (mkRawNatLit v)
  | "add", [a,b] => mkAppM ``BitVec.add #[a,b]
  | "sub", [a,b] => mkAppM ``BitVec.sub #[a,b]
  | "lt", [a,b] => mkAppM ``BitVec.ult #[a,b]
  | "le", [a,b] => mkAppM ``BitVec.ule #[a,b]
  | "eq", [a,b] => mkAppM ``BEq.beq #[a,b]
  | "not", [a] => mkAppM ``Bool.not #[a]
  | "ite", [a,b,c] => mkAppM ``cond #[a,b,c]
  | _, _ => throwError "bad node {n.op}"

def direct (g : Goal) : MetaM Expr := do
  let binders ← g.inputs.mapIdxM fun i s => do
    pure ((s!"x{i}").toName, fun _ => scalar s)
  withLocalDeclsD binders fun xs => do
    let mut vs := #[]
    for n in g.nodes do
      let v ← buildNode n xs vs
      unless ← isDefEq (← inferType v) (← scalar n.sort) do throwError "invalid node type"
      vs := vs.push v
    let some root := vs[g.root]? | throwError "invalid root"
    unless (← isDefEq (← inferType root) (mkConst ``Bool)) do throwError "non-Boolean root"
    mkForallFVars xs (← mkEq root (mkConst ``Bool.true))

def allowed (s : String) : Bool :=
  ["∀", "Eq", "Bool", "Bool.true", "Bool.false", "Bool.not", "BitVec", "BitVec.ofNat",
    "BitVec.add", "BitVec.sub", "BitVec.ult", "BitVec.ule", "BEq.beq", "cond"].contains s ||
  s.toNat?.isSome || (s.startsWith "x" && (s.drop 1).toNat?.isSome)

def textGoal (src : String) : TermElabM Expr := do
  -- Restrict term elaboration to the generator's vocabulary. No tactic
  -- scripts, macros supplied by the caller, quotations or proof holes.
  for tok in src.split (fun ch => ch.isWhitespace || "():,=".toList.contains ch) do
    unless tok.isEmpty || allowed tok do throwError "unexpected token {tok}"
  let .ok stx := Parser.runParserCategory (← getEnv) `term src | throwError "bad syntax"
  let term ← Term.elabTermEnsuringType stx (some (mkSort .zero))
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars term

def validate (e : Expr) : TermElabM Unit := do
  if e.hasMVar || e.hasFVar || e.hasLooseBVars || e.hasSorry || (← Core.getMessageLog).hasErrors then
    throwError "invalid term or elaboration error"

def process (r : Request) : TermElabM Response := do
  if r.mode == "ping" then return {status := "ready"}
  let t₀ ← IO.monoNanosNow
  let target ← match r.mode with
    | "text" | "compare" => textGoal r.source
    | "direct" => direct r.goal
    | _ => throwError "unknown mode"
  validate target
  if r.mode == "compare" then
    let other ← direct r.goal
    validate other
    unless ← isDefEq target other do throwError "goal mismatch"
    return {status := "equal", build_ns := (← IO.monoNanosNow) - t₀}
  let t₁ ← IO.monoNanosNow
  let goal ← mkFreshExprMVar target
  let tac ← `(tactic| bv_decide)
  try
    let rest ← Tactic.run goal.mvarId! (Tactic.evalTactic tac)
    unless rest.isEmpty do throwError "remaining goals"
  catch ex =>
    let msg ← ex.toMessageData.toString
    -- Fail closed on unexpected exceptions, including missing SAT binaries.
    -- These search diagnostics are specific to the pinned Lean release.
    let failure := msg.startsWith "The prover found a counterexample" ||
      msg.startsWith "The prover found a potentially spurious counterexample" ||
      msg.startsWith "None of the hypotheses are in the supported BitVec fragment" ||
      msg.startsWith "The SAT solver timed out" || msg == "remaining goals"
    return {status := if failure then "unproved" else "error", build_ns := t₁-t₀, proof_ns := (← IO.monoNanosNow)-t₁, detail := msg}
  let proof ← instantiateMVars goal
  validate proof
  let t₂ ← IO.monoNanosNow
  let decl := Declaration.thmDecl { name := `ProofBench_result, type := target, value := proof, levelParams := [] }
  let env ← getEnv
  match env.addDeclCore 0 decl none true with
  | .error _ => throwError "kernel rejected declaration"
  | .ok _ => return {status := "checked", build_ns := t₁-t₀, proof_ns := t₂-t₁, check_ns := (← IO.monoNanosNow)-t₂}

def serve (env : Environment) (line : String) : IO Response := do
  let .ok req := Json.parse line >>= fromJson? (α := Request) | return {status := "error", detail := "invalid request"}
  let ctx : Core.Context := {fileName := "<bench>", fileMap := default, initHeartbeats := (← IO.getNumHeartbeats)}
  try
    let (response, _) ← ((process req).run'.run').toIO ctx {env := env}
    return response
  catch e =>
    return {status := "error", detail := e.toString}

end ProofBench

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{module := `Lean}] {} (loadExts := true)
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let res ← ProofBench.serve env line
    stdout.putStrLn (toJson res).compress
    stdout.flush
