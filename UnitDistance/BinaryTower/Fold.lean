module

public import UnitDistance.BinaryTower.Raw

@[expose] public section

/-!
# Translating the coefficient equations to seven generators

Letters here have indices k = 0,...,5 and the last letter denotes u-1.
The original signed index is i + shift - (7+j). We add 48 before division
by six. This changes the quotient by eight, and u^8 = 1 through degree seven.
-/

namespace UnitDistance.BinaryTower.Trace.Raw
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The retained powers in (1+v)^d. -/
def powers (d n : ℕ) :=
  (List.range (n+1)).filter fun r => r &&& d == r

def translate (off : ℕ) : List ℕ → ℕ → ℕ → Poly
  | [], last, v =>
    (powers last (7-size v)).map fun r => v * 8^r
  | i::is, last, v =>
    let a := i + off
    let h := (a/6)%8
    if 7 ≤ size v + is.length then [] else
      (powers ((last+8-h)%8) (6-size v-is.length)).flatMap fun r =>
        translate off is h (v * 8^(r+1) + (6-a%6))

def foldWord (j shift w : ℕ) : Poly :=
  translate (41+shift-j) (unpack 5 (len w) w).reverse 0 1

abbrev Label := ℕ × ℕ

def labels (C : Cut) : List Label := (0,2) :: C.early

def sourcePoly (T : Tree) (l : Label) : Option Poly :=
  T.get (2^(7+l.1)) (l.2*128) 7

/-- Match a full translated equation to the rule table. The table and the
auxiliary parity data can be chosen by any method. -/
def checkTranslation (S : System) (T : Tree) (C : Cut) (i table path : ℕ) : Bool :=
  let l := (labels C)[i/6]?.getD (0,0)
  match sourcePoly T l with
  | none => false
  | some w =>
    matchesAll (w.flatMap (foldWord l.1 (i%6)) ++ S.pieces i 7) table path

def agreesAt (S : System) (T : Tree) (C : Cut) (i : ℕ) : Prop :=
  let l := (labels C)[i/6]?.getD (0,0)
  ∃ w, sourcePoly T l = some w ∧
    EqualModTwo (w.flatMap (foldWord l.1 (i%6))) (S.pieces i 7)

theorem checkTranslation_sound {S : System} {T : Tree} {C : Cut} {i table path : ℕ}
    (h : checkTranslation S T C i table path = true) : agreesAt S T C i := by
  unfold checkTranslation at h
  unfold agreesAt
  dsimp only at h ⊢
  split at h
  · contradiction
  next w hw =>
    refine ⟨w,hw,?_⟩
    intro A _ twice f
    have hz := matchesAll_sound twice f _ _ _ h
    rw [List.map_append, List.sum_append] at hz
    generalize ((w.flatMap _).map f).sum = x at hz ⊢
    generalize ((S.pieces i 7).map f).sum = y at hz ⊢
    rw [← add_zero x, ← twice y, ← add_assoc, hz, zero_add]

def fits (S : System) (C : Cut) : Prop :=
  S.rules.length = 6 * (labels C).length ∧
  S.shifts = (labels C).map (fun l => max 2 (ones l.2)) ∧
  ∀ l ∈ labels C, l.1 ≤ 41

def validLayer (S : System) (i : ℕ) (r : List Block) :=
  r.length == 8 && (List.range 8).all fun d =>
    (Block.read (r[d]?.getD (0,0)) 22).all fun w =>
      size w == d && decide (S.shift i ≤ d) && validWord w

def validLayers (S : System) :=
  S.rules.zipIdx.all fun p => validLayer S p.2 p.1

def Translated (S : System) (T : Tree) (C : Cut) : Prop :=
  fits S C ∧ validLayers S = true ∧ ∀ i < S.rules.length, agreesAt S T C i

theorem all_agree {S : System} {T : Tree} {C : Cut} (keys : List (ℕ × ℕ × ℕ))
    (hn : keys.map Prod.fst = List.range S.rules.length)
    (h : ∀ k ∈ keys, checkTranslation S T C k.1 k.2.1 k.2.2 = true) :
    ∀ i < S.rules.length, agreesAt S T C i := by
  intro i hi
  have he := List.mem_range.mpr hi
  rw [← hn] at he
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
  exact checkTranslation_sound (h k hk)

theorem both_agree {S : System} {T : Tree} {C : Cut} {p q : List (ℕ × ℕ × ℕ)}
    (hp : ∀ k ∈ p, checkTranslation S T C k.1 k.2.1 k.2.2 = true)
    (hq : ∀ k ∈ q, checkTranslation S T C k.1 k.2.1 k.2.2 = true) :
    ∀ k ∈ p ++ q, checkTranslation S T C k.1 k.2.1 k.2.2 = true := by
  intro k h
  exact (List.mem_append.mp h).elim (hp k) (hq k)

end UnitDistance.BinaryTower.Trace.Raw
