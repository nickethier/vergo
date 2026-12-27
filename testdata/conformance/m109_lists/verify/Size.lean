import Model

-- Size is the number of nodes, counted once for each way to reach them.
def Contract : Prop :=
  ∀ (t : GoRecords.TreePointer) (fuel : Nat), t.nodes < fuel → t.nodes < 2147483648 →
    implementation t fuel = .done t.nodes
