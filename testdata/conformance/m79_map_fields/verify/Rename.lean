import Model

-- A label named "frozen" keeps the name, and no call changes the maps.
def Contract : Prop :=
  ∀ (c : GoRecords.«Config») (name : List (BitVec 8)),
    implementation c name =
      { c with f_Name := if (c.f_Labels.lookup [102, 114, 111, 122, 101, 110]).isSome then c.f_Name else name }
