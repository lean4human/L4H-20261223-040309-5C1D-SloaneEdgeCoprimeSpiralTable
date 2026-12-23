import EdgeFastGeometry
import EdgeMasks

open Nat

def maskFamily (ps : List (ℕ × ℕ)) : ℕ :=
  ps.foldr (fun pt s => repeatedMask pt.1 pt.2 ||| s) 0

theorem maskFamily_sound {ps : List (ℕ × ℕ)} {x : ℕ}
    (hp : ∀ pt ∈ ps, 1 < pt.1) (hx : (maskFamily ps).testBit x = true) :
    ∃ pt ∈ ps, pt.1 ∣ x := by
  induction ps with
  | nil => simp [maskFamily] at hx
  | cons pt ps ih =>
    change (repeatedMask pt.1 pt.2 ||| maskFamily ps).testBit x = true at hx
    rw [Nat.testBit_or,Bool.or_eq_true] at hx
    rcases hx with hx | hx
    · have hpos : 0 < pt.1 := by have := hp pt (List.mem_cons_self ..); omega
      exact ⟨pt,List.mem_cons_self .., (repeat_mask_bit _ _ _ hpos).1 hx |>.1⟩
    · obtain ⟨q,hq,hxq⟩ := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) hx
      exact ⟨q,List.mem_cons_of_mem _ hq,hxq⟩

def stepValid (a : ℕ → ℕ) (ps : List (ℕ × ℕ)) (j used : ℕ) : Bool :=
  let n := a j
  if j = 0 then !used.testBit n && decide (0 < n)
  else
    !used.testBit n && decide (0 < n) &&
    (edgeFastEarlier j).all (fun i => decide (Nat.Coprime n (a i))) &&
    ps.all (fun pt => decide (1 < pt.1) && (edgeFastEarlier j).any (fun i => decide (pt.1 ∣ a i))) &&
    decide (((used ||| maskFamily ps ||| 1) &&& ((1 <<< n)-1)) = ((1 <<< n)-1))

def UsedMatches (a : ℕ → ℕ) (j u : ℕ) : Prop :=
  ∀ x : ℕ, u.testBit x = true ↔ ∃ i < j, a i = x

theorem used_insert {a : ℕ → ℕ} {j u : ℕ} (hu : UsedMatches a j u) :
    UsedMatches a (j+1) (u ||| (1 <<< a j)) := by
  intro x
  rw [Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,Bool.or_eq_true,hu,decide_eq_true_eq]
  constructor
  · rintro (⟨i,hi,he⟩ | he)
    · exact ⟨i,by omega,he⟩
    · exact ⟨j,by omega,he⟩
  · rintro ⟨i,hi,he⟩
    by_cases h : i=j
    · exact Or.inr (h ▸ he)
    · exact Or.inl ⟨i,by omega,he⟩

theorem step_correct {a : ℕ → ℕ} {ps : List (ℕ × ℕ)} {j u : ℕ}
    (hu : UsedMatches a j u) (hj : 0 < j) (hc : stepValid a ps j u = true) :
    edgeSpiralStep a j := by
  simp only [stepValid,show j ≠ 0 from by omega,ite_false,Bool.and_eq_true,
    decide_eq_true_eq,List.all_eq_true,List.any_eq_true,edgeFastEarlier_eq] at hc
  rcases hc with ⟨⟨⟨⟨hused,hval⟩,hn⟩,hps⟩,hcover⟩
  refine ⟨⟨hval,?_⟩,?_⟩
  · intro i hi
    constructor
    · intro hh
      have he := (hu (a j)).2 ⟨i,hi,hh⟩
      simp [he] at hused
    · intro hnear
      exact hn i (edge_earlier_complete hi hnear)
  · intro x hx
    by_contra! hlt
    have hm := congrArg (fun m : ℕ => m.testBit x) hcover
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true hlt,
      Bool.and_true,Nat.testBit_or,Nat.testBit_or,Bool.or_eq_true,Bool.or_eq_true] at hm
    rcases hm with (h|h)|h
    · obtain ⟨i,hi,he⟩ := (hu x).1 h
      exact (hx.2 i hi).1 he
    · obtain ⟨pt,hp,hd⟩ := maskFamily_sound (fun pt hp => (hps pt hp).1) h
      obtain ⟨i,hi,hdi⟩ := (hps pt hp).2
      have hg := Nat.dvd_gcd hd hdi
      rw [(hx.2 i (edge_earlier_sound hi).1).2 (edge_earlier_sound hi).2 |>.gcd_eq_one] at hg
      have := Nat.dvd_one.mp hg
      have := (hps pt hp).1
      omega
    · have h3 : x < 1 := by
        change (2^1-1).testBit x = true at h
        rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at h
        exact h
      have hpos := hx.1
      omega

def scan (a : ℕ → ℕ) (cover : ℕ → List (ℕ×ℕ)) (j u : ℕ) : ℕ → Option ℕ
  | 0 => some u
  | n+1 => if stepValid a (cover j) j u then scan a cover (j+1) (u ||| (1 <<< a j)) n else none

theorem scan_correct {a : ℕ → ℕ} {cover : ℕ → List (ℕ×ℕ)} {j u n v : ℕ}
    (hu : UsedMatches a j u) (hc : scan a cover j u n = some v) :
    UsedMatches a (j+n) v ∧ ∀ k, j ≤ k → k < j+n → 0<k → edgeSpiralStep a k := by
  induction n generalizing j u v with
  | zero =>
    simp only [scan,Option.some.injEq] at hc
    subst v
    exact ⟨by simpa using hu,fun k hk hk' _ => by omega⟩
  | succ n ih =>
    simp only [scan] at hc
    split at hc
    · rename_i hstep
      obtain ⟨hm,hg⟩ := ih (used_insert hu) hc
      refine ⟨by rwa [show j+(n+1)=(j+1)+n by omega],?_⟩
      intro k hkj hkn hk4
      by_cases he : k=j
      · subst k
        exact step_correct hu hk4 hstep
      · exact hg k (by omega) (by omega) hk4
    · contradiction
