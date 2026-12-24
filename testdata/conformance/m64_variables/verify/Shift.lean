import Model

-- The sum of the two levels wraps to eight bits before the lookup. The names
-- are debug for -1, info for 0 and warn for 1.
def Contract : Prop :=
  ∀ l by_ : Int,
    implementation l by_ =
      match (BitVec.ofInt 8 (l + by_)).toInt with
      | -1 => [100, 101, 98, 117, 103]
      | 0 => [105, 110, 102, 111]
      | 1 => [119, 97, 114, 110]
      | _ => []
