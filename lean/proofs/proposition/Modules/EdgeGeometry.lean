import Target
import Mathlib.Tactic

def edgeIndex (p : ℤ × ℤ) : ℕ :=
  let r := max (max p.1 (-p.1)) (max p.2 (-p.2))
  if r = 0 then 0 else
  let d := if p.1 = r ∧ p.2 < r then r - 1 - p.2
    else if p.2 = -r then 3*r - 1 - p.1
    else if p.1 = -r then p.2 + 5*r - 1
    else p.1 + 7*r - 1
  ((2*r-1)^2 + d).toNat

theorem edge_ring_bounds (k : ℕ) (hk : 0 < k) :
    let r : ℤ := (↑((Nat.sqrt k + 1) / 2 : ℕ))
    0 < r ∧ (2*r-1)^2 ≤ (k : ℤ) ∧ (k : ℤ) < (2*r+1)^2 := by
  let m := Nat.sqrt k
  let n := (m+1)/2
  have hs : m*m ≤ k := Nat.sqrt_le k
  have ht : k < (m+1)*(m+1) := Nat.lt_succ_sqrt k
  have hm : 1 ≤ m := Nat.le_sqrt.mpr (by omega)
  have hn : 1 ≤ n := by dsimp [n]; omega
  have ha : (2*n:ℕ) ≤ m+1 := by dsimp [n]; omega
  have hb : m ≤ 2*n := by dsimp [n]; omega
  have hs' : (m:ℤ)*(m:ℤ) ≤ k := by exact_mod_cast hs
  have ht' : (k:ℤ) < ((m:ℤ)+1)*((m:ℤ)+1) := by exact_mod_cast ht
  have hn' : 1 ≤ (n:ℤ) := by exact_mod_cast hn
  have ha' : 2*(n:ℤ) ≤ (m:ℤ)+1 := by exact_mod_cast ha
  have hb' : (m:ℤ) ≤ 2*(n:ℤ) := by exact_mod_cast hb
  change 0 < (n:ℤ) ∧ (2*(n:ℤ)-1)^2 ≤ (k:ℤ) ∧ (k:ℤ) < (2*(n:ℤ)+1)^2
  refine ⟨by omega, ?_, ?_⟩
  · nlinarith [mul_nonneg (show 0 ≤ (m:ℤ)-(2*(n:ℤ)-1) by omega) (show 0 ≤ (m:ℤ)+(2*(n:ℤ)-1) by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ (2*(n:ℤ)+1)-((m:ℤ)+1) by omega) (show 0 ≤ (2*(n:ℤ)+1)+((m:ℤ)+1) by omega)]

theorem edge_index_roundtrip (k : ℕ) : edgeIndex (edgeSpiralCell k) = k := by
  by_cases hk : k=0
  · subst k; decide
  let r : ℤ := (↑((Nat.sqrt k + 1) / 2 : ℕ))
  let d : ℤ := (k : ℤ)-(2*r-1)^2
  obtain ⟨hr,hlo,hhi⟩ := edge_ring_bounds k (by omega)
  change 0 < r at hr
  change (2*r-1)^2 ≤ (k:ℤ) at hlo
  change (k:ℤ) < (2*r+1)^2 at hhi
  have hd : 0 ≤ d := by dsimp [d]; omega
  have hmax : d < 8*r := by dsimp [d]; nlinarith
  have hsum : (2*r-1)^2+d = k := by dsimp [d]; ring
  have hne : r ≠ 0 := by omega
  unfold edgeSpiralCell
  simp only [hk,ite_false]
  change edgeIndex (if d < 2*r then (r,r-1-d) else if d < 4*r then (3*r-1-d,-r)
    else if d < 6*r then (-r,d-5*r+1) else (d-7*r+1,r)) = k
  split_ifs with h1 h2 h3
  · have hm : max (max r (-r)) (max (r-1-d) (-(r-1-d))) = r := by omega
    have hc : r-1-d < r := by omega
    simp only [edgeIndex,hm,hne,ite_false,true_and,hc,ite_true]
    rw [show r-1-(r-1-d)=d by ring, hsum]
    simp
  · have hm : max (max (3*r-1-d) (-(3*r-1-d))) (max (-r) (-(-r))) = r := by omega
    have hc : 3*r-1-d ≠ r := by omega
    simp only [edgeIndex,hm,hne,ite_false,hc,false_and,ite_true]
    rw [show 3*r-1-(3*r-1-d)=d by ring,hsum]
    simp
  · have hm : max (max (-r) (-(-r))) (max (d-5*r+1) (-(d-5*r+1))) = r := by omega
    have hc : -r ≠ r := by omega
    have hc' : d-5*r+1 ≠ -r := by omega
    simp only [edgeIndex,hm,hne,ite_false,hc,false_and,hc',ite_true]
    rw [show (d-5*r+1)+5*r-1=d by ring,hsum]
    simp
  · have hm : max (max (d-7*r+1) (-(d-7*r+1))) (max r (-r)) = r := by omega
    have hc : ¬ r < r := by omega
    have hc' : r ≠ -r := by omega
    have hc'' : d-7*r+1 ≠ -r := by omega
    simp only [edgeIndex,hm,hne,ite_false,hc,and_false,hc',hc'']
    rw [show (d-7*r+1)+7*r-1=d by ring,hsum]
    simp

def edgeOffsets (p : ℤ × ℤ) : List (ℤ × ℤ) :=
  [(p.1-1,p.2),(p.1+1,p.2),(p.1,p.2-1),(p.1,p.2+1)]

instance : DecidableRel edgeSpiralNear := fun i j => by unfold edgeSpiralNear; infer_instance

def edgeEarlier (j : ℕ) : List ℕ :=
  ((edgeOffsets (edgeSpiralCell j)).map edgeIndex).filter (fun i => decide (i < j ∧ edgeSpiralNear i j))

theorem edge_earlier_complete {i j : ℕ} (hij : i < j) (hn : edgeSpiralNear i j) : i ∈ edgeEarlier j := by
  let p := edgeSpiralCell i
  let q := edgeSpiralCell j
  change (p.1-q.1).natAbs+(p.2-q.2).natAbs=1 at hn
  have hcases : (p.1=q.1-1 ∧ p.2=q.2) ∨ (p.1=q.1+1 ∧ p.2=q.2) ∨
      (p.1=q.1 ∧ p.2=q.2-1) ∨ (p.1=q.1 ∧ p.2=q.2+1) := by omega
  have hm : p ∈ edgeOffsets q := by
    rcases hcases with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩ <;>
      simp [edgeOffsets,Prod.ext_iff,x,y]
  apply List.mem_filter.mpr
  exact ⟨List.mem_map.mpr ⟨p,hm,edge_index_roundtrip i⟩, by simp [hij, show edgeSpiralNear i j from hn]⟩

theorem edge_earlier_sound {i j : ℕ} (h : i ∈ edgeEarlier j) :
    i < j ∧ edgeSpiralNear i j := of_decide_eq_true (List.mem_filter.mp h).2
