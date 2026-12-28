namespace Vergo

/- What a call to unknown code returns. The key names the call and the number says
   which part of the result this is. These functions are opaque, so a proof can
   use only that each result is a value of its Go type. In particular, it cannot
   use that two calls return the same, because no two calls have the same key. -/

opaque answerBits (width : Nat) (key : List (BitVec 8)) (part : Nat) : BitVec width

opaque answerBool (key : List (BitVec 8)) (part : Nat) : Bool

opaque rawText (key : List (BitVec 8)) (part : Nat) :
    { text : List (BitVec 8) // text.length ≤ 9223372036854775807 } := ⟨[], by decide⟩

def answerText (key : List (BitVec 8)) (part : Nat) : List (BitVec 8) := (rawText key part).val

theorem answerText_range (key : List (BitVec 8)) (part : Nat) :
    (answerText key part).length ≤ 9223372036854775807 := (rawText key part).property

opaque rawInt8 (key : List (BitVec 8)) (part : Nat) :
    { n : Int // -128 ≤ n ∧ n ≤ 127 } := ⟨0, by decide⟩

def answerInt8 (key : List (BitVec 8)) (part : Nat) : Int := (rawInt8 key part).val

theorem answerInt8_range (key : List (BitVec 8)) (part : Nat) :
    -128 ≤ answerInt8 key part ∧ answerInt8 key part ≤ 127 := (rawInt8 key part).property

opaque rawInt16 (key : List (BitVec 8)) (part : Nat) :
    { n : Int // -32768 ≤ n ∧ n ≤ 32767 } := ⟨0, by decide⟩

def answerInt16 (key : List (BitVec 8)) (part : Nat) : Int := (rawInt16 key part).val

theorem answerInt16_range (key : List (BitVec 8)) (part : Nat) :
    -32768 ≤ answerInt16 key part ∧ answerInt16 key part ≤ 32767 := (rawInt16 key part).property

opaque rawInt32 (key : List (BitVec 8)) (part : Nat) :
    { n : Int // -2147483648 ≤ n ∧ n ≤ 2147483647 } := ⟨0, by decide⟩

def answerInt32 (key : List (BitVec 8)) (part : Nat) : Int := (rawInt32 key part).val

theorem answerInt32_range (key : List (BitVec 8)) (part : Nat) :
    -2147483648 ≤ answerInt32 key part ∧ answerInt32 key part ≤ 2147483647 := (rawInt32 key part).property

opaque rawInt64 (key : List (BitVec 8)) (part : Nat) :
    { n : Int // -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807 } := ⟨0, by decide⟩

def answerInt64 (key : List (BitVec 8)) (part : Nat) : Int := (rawInt64 key part).val

theorem answerInt64_range (key : List (BitVec 8)) (part : Nat) :
    -9223372036854775808 ≤ answerInt64 key part ∧ answerInt64 key part ≤ 9223372036854775807 := (rawInt64 key part).property

/- A slice from unknown code. Its elements are values of their Go type, which good
   says as far as their Lean type does not. -/
opaque rawList {α : Type} (limit : Nat) (good : α → Prop) (key : List (BitVec 8)) (part : Nat) :
    { list : List α // list.length ≤ limit ∧ ∀ x ∈ list, good x } := ⟨[], by simp⟩

def answerList {α : Type} (limit : Nat) (good : α → Prop) (key : List (BitVec 8)) (part : Nat) : List α :=
  (rawList limit good key part).val

theorem answerList_size {α : Type} (limit : Nat) (good : α → Prop) (key : List (BitVec 8)) (part : Nat) :
    ((answerList limit good key part).length : Int) ≤ limit := Int.ofNat_le.mpr (rawList limit good key part).property.1

theorem answerList_range {α : Type} (limit : Nat) (good : α → Prop) (key : List (BitVec 8)) (part : Nat) :
    ∀ x ∈ answerList limit good key part, good x := (rawList limit good key part).property.2

end Vergo
