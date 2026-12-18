-- A deliberately sparse subset of Take's valid input space.
abbrev restricted (remaining n : Nat) : Prop := 0 < n ∧ n = remaining

def admit : List String → Bool
  | [q, request] =>
    match q.toNat?, request.toNat? with
    | some remaining, some n => decide (restricted remaining n)
    | _, _ => false
  | _ => false

-- Every admitted wire row decodes to a nonzero request that exactly fits.
theorem admission_sound (xs : List String) (h : admit xs = true) :
    ∃ q request remaining n, xs = [q, request] ∧
      q.toNat? = some remaining ∧ request.toNat? = some n ∧ restricted remaining n := by
  unfold admit at h
  split at h
  · split at h
    · exact ⟨_, _, _, _, rfl, by assumption, by assumption, of_decide_eq_true h⟩
    · contradiction
  · contradiction
