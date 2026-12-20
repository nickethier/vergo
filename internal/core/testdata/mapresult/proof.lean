
-- Pointer values are opaque heap identities. Zero represents nil.
open GoRecords
private def clean (m : BoolCounts) : BoolCounts :=
  ⟨m.f_HasFalse, if m.f_HasFalse then m.f_FalseCount else 0,
   m.f_HasTrue, if m.f_HasTrue then m.f_TrueCount else 0⟩

theorem copy_result (id pad : Token) (m unused : BoolCounts) :
    implementation id pad m unused =
      (if id = 0 then ⟨0, ⟨false,0,false,0⟩⟩ else ⟨3, clean m⟩,
       m, if id ≠ 0 ∧ id = pad then m else unused) := by
  rcases m with ⟨a,x,b,y⟩
  by_cases h : id = 0
  · simp [implementation, h]
  by_cases eq : id = pad
  · subst pad; cases a <;> cases b <;> simp_all [implementation, clean]
  cases a <;> cases b <;> simp_all [implementation, clean]

-- Overwriting a key in the fresh object leaves the source binding intact.
-- A write through the copied pointer is visible through the original key.
theorem shared_payload (id pad token : Token) (m unused : BoolCounts)
    (live : id ≠ 0) (present : m.f_HasTrue = true) (nonnull : m.f_TrueCount ≠ 0)
    (heap : Token → BitVec 64) (value : BitVec 64) :
    let (result, source, _) := implementation id pad m unused
    let updated := {result.f_Contents with f_TrueCount := token}
    let write := fun k => if k = result.f_Contents.f_TrueCount then value else heap k
    result.f_Origin = 3 ∧ updated.f_TrueCount = token ∧ source = m ∧
      result.f_Contents.f_HasTrue = true ∧ result.f_Contents.f_TrueCount ≠ 0 ∧
      write source.f_TrueCount = value := by
  rw [copy_result]
  simp_all [clean]
