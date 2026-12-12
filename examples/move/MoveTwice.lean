import Contract

private theorem two_requests : TwoRequests := by
  intro p n m ha hb hn hm
  obtain ⟨first, a, b, sum⟩ := Transfer.proved p n ha hb hn
  obtain ⟨second, _, _, total⟩ := Transfer.proved _ m a b hm
  constructor
  · unfold implementation
    rw [second, first]
    rfl
  · exact total.trans sum

private theorem fold_conservation : FoldConservation := by
  intro p ns
  induction ns generalizing p with
  | nil => intro _ _ _; rfl
  | cons n ns ih =>
    intro ha hb bounds
    obtain ⟨_, a, b, sum⟩ := Transfer.proved p n ha hb (bounds n (by simp))
    exact (ih _ a b (fun m h => bounds m (List.mem_cons_of_mem _ h))).trans sum

theorem proved : Contract := ⟨two_requests, fold_conservation⟩
