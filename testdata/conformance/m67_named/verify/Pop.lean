import Model

-- Pop gives back what Push put there, and reports an empty stack.
def Contract : Prop :=
  implementation ⟨[]⟩ = .done (0, false, ⟨[]⟩) ∧
    ∀ (xs : List Int) (x : Int), xs.length < 2147483647 →
      implementation ⟨xs ++ [x]⟩ = .done (x, true, ⟨xs⟩)
