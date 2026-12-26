import Model

-- Renew sets the time of the token to the time of the request and leaves the rest
-- alone. The location of a time is not part of this.
def Contract : Prop :=
  ∀ (q : GoRecords.«Query»),
    implementation q = ⟨q.f_Now, ⟨q.f_Now, q.f_Token.f_TTL⟩⟩
