/- Rewriting rules for the interpreter. Each holds by definition, but the proof
   hides that from simp. It then rewrites with a congruence step, and the kernel
   never has to unfold an expression that contains a large literal. -/
namespace Vergo.Stepwise

theorem eval_yield {α : Type} (a : α) : eval (.yield a) = a := Eq.trans rfl rfl
theorem eval_branch {α : Type} (p : Prop) [d : Decidable p] (yes no : Code α) :
    eval (.branch p yes no) = @ite α p d (eval yes) (eval no) := Eq.trans rfl rfl
theorem value_val {α : Type} (x : α) : value (.val x) = x := Eq.trans rfl rfl
theorem value_unary {α β : Type} (f : α → β) (x : Expr α) :
    value (.unary f x) = f (value x) := Eq.trans rfl rfl
theorem value_binary {α β γ : Type} (f : α → β → γ) (x : Expr α) (y : Expr β) :
    value (.binary f x y) = f (value x) (value y) := Eq.trans rfl rfl
theorem wrap_mod (n m : Nat) : wrap n m = n % m := Eq.trans rfl rfl

end Vergo.Stepwise
