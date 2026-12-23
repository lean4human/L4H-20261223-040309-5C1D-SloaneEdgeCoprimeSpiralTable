import EdgeData

theorem run_block {b : ℕ} (hc : ∀ u < 10, chunkCheck b u) (hend : intermediateState b 10 = checkpoint (b+1))
    (hin : UsedMatches edgeValue (250*b) (checkpoint b)) :
    UsedMatches edgeValue (250*(b+1)) (checkpoint (b+1)) ∧
      ∀ j, 250*b ≤ j → j < 250*(b+1) → 0 < j → edgeSpiralStep edgeValue j := by
  have next (u : ℕ) (hu : u ≤ 10) : UsedMatches edgeValue (250*b+25*u) (intermediateState b u) := by
    induction u with
    | zero => simpa [intermediateState,addValues] using hin
    | succ u ih =>
      have hcorrect := (scan_correct (ih (by omega)) (hc u (by omega))).1
      rwa [show 250*b+25*(u+1) = 250*b+25*u+25 by omega]
  refine ⟨?_,?_⟩
  · have h := next 10 (by decide)
    rw [hend,show 250*b+25*10=250*(b+1) by omega] at h
    exact h
  · intro j hlo hhi hj
    let u := (j-250*b)/25
    have hu : u < 10 := by dsimp [u]; omega
    have hjl : 250*b+25*u ≤ j := by dsimp [u]; omega
    have hjr : j < 250*b+25*u+25 := by dsimp [u]; omega
    exact (scan_correct (next u (by omega)) (hc u hu)).2 j hjl hjr hj

theorem all_greedy (hc : ∀ b < 40, ∀ u < 10, chunkCheck b u)
    (hend : ∀ b < 40, intermediateState b 10 = checkpoint (b+1)) :
    ∀ j, 0 < j → j < 10000 → edgeSpiralStep edgeValue j := by
  have base : UsedMatches edgeValue 0 (checkpoint 0) := by
    have hz : checkpoint 0 = 0 := by decide
    intro x
    simp [hz]
  have recover (b : ℕ) (hb : b ≤ 40) : UsedMatches edgeValue (250*b) (checkpoint b) := by
    induction b with
    | zero => simpa using base
    | succ b ih => exact (run_block (hc b (by omega)) (hend b (by omega)) (ih (by omega))).1
  intro j h4 hj
  let b := j / 250
  have hb : b < 40 := by dsimp [b]; omega
  exact (run_block (hc b hb) (hend b hb) (recover b (by omega))).2 j (by dsimp [b]; omega) (by dsimp [b]; omega) h4
