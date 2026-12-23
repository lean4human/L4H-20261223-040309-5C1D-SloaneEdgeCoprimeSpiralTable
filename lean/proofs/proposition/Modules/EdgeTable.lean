import EdgeData

def decodeTriples : List Char → List ℕ
  | a::b::c::rest => (52*(52*edgeSpiralDigit a+edgeSpiralDigit b)+edgeSpiralDigit c)::decodeTriples rest
  | _ => []

theorem decodeTriples_get (cs : List Char) (k v : ℕ) (h : (decodeTriples cs)[k]? = some v) :
    v = ((cs.drop (3*k)).take 3).foldl (fun total ch => 52*total+edgeSpiralDigit ch) 0 := by
  induction k generalizing cs with
  | zero =>
    cases cs with
    | nil => simp [decodeTriples] at h
    | cons a rest =>
      cases rest with
      | nil => simp [decodeTriples] at h
      | cons b rest =>
        cases rest with
        | nil => simp [decodeTriples] at h
        | cons c rest => simpa [decodeTriples] using h.symm
  | succ k ih =>
    cases cs with
    | nil => simp [decodeTriples] at h
    | cons a rest =>
      cases rest with
      | nil => simp [decodeTriples] at h
      | cons b rest =>
        cases rest with
        | nil => simp [decodeTriples] at h
        | cons c rest =>
          have h' : (decodeTriples rest)[k]? = some v := by simpa [decodeTriples] using h
          have hp := ih rest h'
          rw [show 3*(k+1)=(3*k)+3 by omega]
          simpa [List.drop_cons, Nat.add_assoc] using hp

def rowCheck (b : ℕ) : Prop :=
  decodeTriples ((edgeSpiralData[b]?).getD "").toList =
    (List.range 100).map (fun i => edgeValue (100*b+i))

theorem row_checked (b i : ℕ) (hi : i < 100) (h : rowCheck b) :
    edgeValue (100*b+i) = edgeSpiralEntry (100*b+i) := by
  have hdiv : (100*b+i)/100 = b := by omega
  have hmod : (100*b+i)%100 = i := by omega
  unfold edgeSpiralEntry
  dsimp only
  rw [hdiv,hmod]
  apply decodeTriples_get _ i _
  unfold rowCheck at h
  rw [h]
  simp [hi]
