import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

def repeatedMask (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => let m := repeatedMask p k; m ||| (m <<< (p * (1 <<< k)))

theorem repeat_mask_bit (p k x : ℕ) (hp : 0 < p) :
    (repeatedMask p k).testBit x = true ↔ p ∣ x ∧ x < p * 2^k := by
  induction k generalizing x with
  | zero =>
    simp only [repeatedMask,pow_zero,mul_one]
    change (2^0).testBit x = true ↔ _
    rw [Nat.testBit_two_pow,decide_eq_true_eq]
    constructor
    · rintro rfl
      exact ⟨dvd_zero _,hp⟩
    · intro ⟨hd,hlt⟩
      by_contra! hh
      have hle := Nat.le_of_dvd (by omega : 0 < x) hd
      omega
  | succ k ih =>
    simp only [repeatedMask,Nat.testBit_or,Nat.testBit_shiftLeft,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,ih]
    rw [Nat.shiftLeft_eq,one_mul]
    rw [pow_succ,← Nat.mul_assoc]
    have hd : p ∣ p*2^k := Nat.dvd_mul_right _ _
    constructor
    · rintro (⟨h1,h2⟩ | ⟨h1,h2,h3⟩)
      · constructor
        · exact h1
        · omega
      · constructor
        · have he : x = x-(p*2^k)+(p*2^k) := by omega
          rw [he]
          exact Nat.dvd_add h2 hd
        · omega
    · rintro ⟨h1,h2⟩
      by_cases h : x < p*2^k
      · exact Or.inl ⟨h1,h⟩
      · exact Or.inr ⟨by omega,Nat.dvd_sub h1 hd,by omega⟩
