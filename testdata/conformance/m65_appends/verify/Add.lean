import Model

-- The item goes to the end, the earlier ones stay, and the total grows by its
-- count unless it wraps around.
def Contract : Prop :=
  ∀ (c : GoRecords.Cart) (it : GoRecords.Item),
    -1073741824 ≤ c.f_Total → c.f_Total < 1073741824 → -1073741824 ≤ it.f_N → it.f_N < 1073741824 →
    implementation c it = { c with f_Items := c.f_Items ++ [it], f_Total := c.f_Total + it.f_N }
