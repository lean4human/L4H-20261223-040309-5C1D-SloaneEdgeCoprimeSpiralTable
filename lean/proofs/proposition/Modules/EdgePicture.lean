import EdgeData

theorem edge_picture_checked : ∀ r c : ℕ, r < 9 → c < 9 → ∃ k : ℕ, k < 81 ∧
    edgeSpiralCell k = ((c : ℤ) - 4, 4 - (r : ℤ)) ∧
    (edgeSpiralPicture[r]?).bind (fun row => row[c]?) = some (edgeValue k) := by
  intro r c hr hc
  let pos : ℤ × ℤ := ((c : ℤ) - 4, 4 - (r : ℤ))
  refine ⟨edgeIndex pos, ?_⟩
  dsimp [pos]
  interval_cases r <;> interval_cases c <;> decide +kernel
