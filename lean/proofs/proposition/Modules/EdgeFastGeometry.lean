import EdgeGeometry

def searchRoot (k lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | t+1 =>
    let mid := (lo+hi)/2
    if mid*mid ≤ k then searchRoot k mid hi t else searchRoot k lo mid t

theorem search_root_correct (k lo hi t : ℕ) (hl : lo*lo ≤ k) (hh : k < hi*hi)
    (hw : hi-lo ≤ 2^t) : searchRoot k lo hi t = Nat.sqrt k := by
  have hpos : lo < hi := by nlinarith
  induction t generalizing lo hi with
  | zero =>
    simp only [searchRoot]
    have hsucc : hi=lo+1 := by simpa using (show hi=lo+1 from by omega)
    have h1 : lo ≤ Nat.sqrt k := by exact Nat.le_sqrt.mpr hl
    have h2 : Nat.sqrt k ≤ lo := by
      by_contra! h
      have h3 := Nat.sqrt_le k
      rw [hsucc] at hh
      nlinarith
    omega
  | succ t ih =>
    simp only [searchRoot]
    let mid := (lo+hi)/2
    have hw' : hi-lo ≤ 2^t*2 := by simpa [pow_succ] using hw
    split
    · next h => exact ih mid hi h hh (by dsimp [mid]; omega) (by dsimp [mid]; omega)
    · next h => exact ih lo mid hl (by dsimp [mid]; omega) (by dsimp [mid]; omega) (by
      by_contra! hm
      have he : mid = lo := by dsimp [mid] at *; omega
      change ¬ mid*mid ≤ k at h
      exact h (he.symm ▸ hl))

def fastRoot (k : ℕ) : ℕ := if k < 16384 then searchRoot k 0 128 7 else Nat.sqrt k

theorem fastRoot_eq (k : ℕ) : fastRoot k = Nat.sqrt k := by
  unfold fastRoot
  split
  · exact search_root_correct k 0 128 7 (by omega) (by omega) (by decide)
  · rfl

def edgeFastCell (k : ℕ) : ℤ × ℤ :=
  if k = 0 then (0, 0) else
  let r : ℤ := (↑((fastRoot k + 1) / 2 : ℕ))
  let d : ℤ := (k : ℤ) - (2 * r - 1) ^ 2
  if d < 2 * r then (r, r - 1 - d)
  else if d < 4 * r then (3 * r - 1 - d, -r)
  else if d < 6 * r then (-r, d - 5 * r + 1)
  else (d - 7 * r + 1, r)

theorem edgeFastCell_eq (k : ℕ) : edgeFastCell k = edgeSpiralCell k := by
  simp only [edgeFastCell,edgeSpiralCell,fastRoot_eq]

def edgeFastEarlier (j : ℕ) : List ℕ :=
  ((edgeOffsets (edgeFastCell j)).map edgeIndex).filter (fun i =>
    let p := edgeFastCell i
    let q := edgeFastCell j
    decide (i < j) && decide ((p.1-q.1).natAbs+(p.2-q.2).natAbs=1))

theorem edgeFastEarlier_eq (j : ℕ) : edgeFastEarlier j = edgeEarlier j := by
  simp only [edgeFastEarlier,edgeEarlier,edgeFastCell_eq]
  apply congrArg (fun pred => List.filter pred ((edgeOffsets (edgeSpiralCell j)).map edgeIndex))
  funext i
  change (decide (i < j) && decide (edgeSpiralNear i j)) = decide (i < j ∧ edgeSpiralNear i j)
  by_cases h1 : i < j <;> by_cases h2 : edgeSpiralNear i j <;> simp [h1,h2]
