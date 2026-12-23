import Model

-- The first result is true when Go returns an error. The receiver is then
-- unchanged.
def Contract : Prop :=
  ∀ (c : GoRecords.Counter) (label : List (BitVec 8)),
    implementation c label =
      if label = [] then (true, c) else (false, { c with f_label := label })
