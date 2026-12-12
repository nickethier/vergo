
namespace OrderedIR
inductive Rel where
  | eq | ne | lt | gt | le | ge

inductive Loop where
  | descending (guard : Rel) (rev : Bool) (early final : Int)
  | ascending (guard stop ret shorter : Rel) (rev : Bool) (early small final : Int)

def body : Loop := @BODY@
def less : Nat → Nat → Bool := @LESS@
def compareWords : Nat → Nat → Int := @COMPARE@

def branch (x y : Int) (yes no : Step) : Rel → Step
  | .eq => if x = y then yes else no
  | .ne => if x ≠ y then yes else no
  | .lt => if x < y then yes else no
  | .gt => if x > y then yes else no
  | .le => if x ≤ y then yes else no
  | .ge => if x ≥ y then yes else no

def read (xs : List Nat) (i : Int) (k : Nat → Step) : Step :=
  if 0 ≤ i ∧ i < (xs.length : Int) then k (xs[i.toNat]?.getD 0) else .invalid

def exec (xs ys : List Nat) (i : Int) : Loop → Step
  | .descending guard rev early last =>
    branch i 0
      (read xs i fun a => read xs (i-1) fun b =>
        if (if rev then less b a else less a b) then .done early else .next (i-1))
      (.done last) guard
  | .ascending guard stop ret shorter rev early small last =>
    branch i ((xs.length : Int))
      (read xs i fun a =>
        branch i ((ys.length : Int)) (.done early)
          (read ys i fun b =>
            let c := if rev then compareWords b a else compareWords a b
            branch c 0 (.done c)
              (if i+1 < (2:Int)^@WIDTH@ then .next (i+1) else .invalid) ret) stop)
      (branch ((xs.length : Int)) ((ys.length : Int)) (.done small) (.done last) shorter)
      guard

def init (xs : List Nat) : Loop → Int
  | .descending .. => (xs.length : Int) - 1
  | .ascending .. => 0

def drive (xs ys : List Nat) : Nat → Int → Step
  | 0, _ => .exhausted
  | f+1, i =>
    match exec xs ys i body with
    | .next j => drive xs ys f j
    | other => other
end OrderedIR

theorem step_valid (xs ys : List Nat) (i : Int) :
    step xs ys i = OrderedIR.exec xs ys i OrderedIR.body := by rfl

theorem run_valid (xs ys : List Nat) (fuel : Nat) (i : Int) :
    run xs ys fuel i = OrderedIR.drive xs ys fuel i := by
  induction fuel generalizing i with
  | zero => rfl
  | succ f ih =>
    rw [run, OrderedIR.drive, step_valid]
    cases OrderedIR.exec xs ys i OrderedIR.body <;> simp [ih]

def Agreement : Prop :=
  (∀ xs ys i, step xs ys i = OrderedIR.exec xs ys i OrderedIR.body) ∧
  (∀ xs ys, implementation xs ys =
    OrderedIR.drive xs ys (xs.length+1) (OrderedIR.init xs OrderedIR.body))

theorem validated : Agreement :=
  ⟨step_valid, fun xs ys => run_valid xs ys _ _⟩
