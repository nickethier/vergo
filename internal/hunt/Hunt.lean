import Support

/-- Writes a result in the form that the Go side of the comparison uses. -/
class Dump (α : Type) where
  dump : α → String

instance : Dump Int := ⟨toString⟩
instance : Dump Nat := ⟨toString⟩
instance : Dump Bool := ⟨toString⟩
instance : Dump (BitVec n) := ⟨fun x => toString x.toNat⟩
instance [Dump α] : Dump (List α) := ⟨fun xs => "[" ++ ",".intercalate (xs.map Dump.dump) ++ "]"⟩
instance [Dump α] : Dump (Vector α n) := ⟨fun xs => Dump.dump xs.toList⟩
instance [Dump α] [Dump β] : Dump (α × β) := ⟨fun x => Dump.dump x.1 ++ " " ++ Dump.dump x.2⟩
