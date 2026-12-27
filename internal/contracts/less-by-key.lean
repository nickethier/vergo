import Model
import SortKey

def Contract : Prop := ∀ x y : Nat, implementation x y < 0 ↔ SortKey.key x < SortKey.key y
