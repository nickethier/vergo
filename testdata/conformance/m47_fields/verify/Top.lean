import Model

-- The slice is a list, so its last element is the top of the stack.
def Contract : Prop :=
  ∀ (l : GoRecords.Lexer), l.f_stack.length < indexLimit →
    implementation l = .done (l.f_stack.getLast?.getD 0)
