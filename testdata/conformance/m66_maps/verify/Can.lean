import Model

-- A missing role has level zero. The sum of the roles wraps to eight bits
-- before the lookup, so adding 256 changes nothing.
def Contract : Prop :=
  (∀ (role : BitVec 8) (by_ : Int), implementation [] role by_ = false) ∧
  ∀ (levels : List (BitVec 8 × Int)) (role : BitVec 8),
    implementation levels role 256 = decide ((levels.lookup role).getD 0 > 0)
