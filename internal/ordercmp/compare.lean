
namespace OrderIR

inductive Operand where
  | arg (i : Nat)
  | lit (n : Nat)

inductive Rel where
  | eq | ne | lt | le | gt | ge

inductive B where
  | lit (b : Bool)
  | cmp (op : Rel) (a b : Operand)
  | call (a : Operand)
  | branch (cond yes no : B)

inductive I where
  | lit (n : Int)
  | branch (cond : B) (yes no : I)

def readArg (x y : Nat) : Operand → Nat
  | .arg i => if i = 0 then x else y
  | .lit n => n

def test (a b : Nat) : Rel → Bool
  | .eq => decide (a = b)
  | .ne => decide (a ≠ b)
  | .lt => decide (a < b)
  | .le => decide (a ≤ b)
  | .gt => decide (a > b)
  | .ge => decide (a ≥ b)

def evalB (f : Nat → Bool) (x y : Nat) : B → Bool
  | .lit b => b
  | .cmp op a b => test (readArg x y a) (readArg x y b) op
  | .call a => f (readArg x y a)
  | .branch c a b => if evalB f x y c then evalB f x y a else evalB f x y b

def evalI (f : Nat → Bool) (x y : Nat) : I → Int
  | .lit n => n
  | .branch c a b => if evalB f x y c then evalI f x y a else evalI f x y b

def helper (x : Nat) := evalB (fun _ => false) x 0 %s

def execute (x y : Nat) : %s := %s helper x y %s
end OrderIR

def Agreement : Prop :=
  (∀ x, unary x = OrderIR.helper x) ∧
  (∀ x y, implementation x y = OrderIR.execute x y)

theorem validated : Agreement := ⟨fun _ => rfl, fun _ _ => rfl⟩
