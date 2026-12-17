module

public import UnitDistance.Ihara.Eight.Coordinate.Core
public import UnitDistance.Ihara.Eight.Raw.Shape
public import UnitDistance.Ihara.Eight.Data

@[expose] public section

/-! Pull binary coefficient readings back through the degree-seven rotation.
The final (clock) letter is killed. The cyclic letters are read once,
in the orientation of the already reversed templates. -/

namespace UnitDistance.Ihara.Eight.Coordinate
open UnitDistance.BinaryTower Presentation
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

variable {W : List (List ℕ)} {d : ℕ} {R : Set (Free (Fin 8))}

def Relations (R : Set (Free (Fin 8))) (n : ℕ) : Prop :=
  ∀ p ∈ R, eval (Raw.turn n) p ∈ level X 9 ∨ ∃ s < 7, ∃ j < 5,
    eval (Raw.turn n) p - ((Raw.folded s j).map (word X)).sum ∈ level X 9

def localLetter (n i : ℕ) : Free (Fin 8) := if i < 7 then Three.seq X n i else 0

theorem turn_letter (n i : ℕ) :
    eval (Raw.turn n) (localLetter n i) = if i < 7 then X i else 0 := by
  unfold localLetter
  split
  · rename_i hi
    rw [Three.seq,eval_X,Raw.turn]
    change (if (n+6*i)%7 < 7 then X ((n+6*((n+6*i)%7))%7) else 0) = X i
    rw [ite_eq_left (Nat.mod_lt _ (by decide : 0 < 7)),
      show (n+6*((n+6*i)%7))%7 = i by omega]
  · exact map_zero _

theorem turn_word (n : ℕ) (w : List ℕ) :
    eval (Raw.turn n) (word (localLetter n) w) =
      if ∀ i ∈ w, i < 7 then word X w else 0 := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [cons,map_mul,turn_letter,ih]
    by_cases hi : i < 7 <;> by_cases hw : ∀ i ∈ w, i < 7 <;> simp [hi,hw]

def pull (n : ℕ) (W : List (List ℕ)) : Free (Fin 8) →ₗ[k] k :=
  (reading W).comp (eval (Raw.turn n)).toLinearMap

theorem pull_word (n : ℕ) (hres : ∀ w ∈ W, ∀ a ∈ w, a < 7) (w : List ℕ) :
    pull n W (word (localLetter n) w) = reading W (word X w) := by
  change reading W (eval (Raw.turn n) (word (localLetter n) w)) = _
  rw [turn_word]
  split
  · rfl
  · rename_i h
    have hw : w ∉ W := fun he => h (hres w he)
    rw [map_zero,reading_word,List.count_eq_zero_of_not_mem hw,Nat.cast_zero]

theorem turn_depth (n : ℕ) (w : List (Fin 8)) :
    word (Raw.turn n) w ∈ level X w.length := by
  induction w with
  | nil => exact unit X
  | cons i w ih =>
    rw [cons,List.length_cons,Nat.add_comm]
    exact Presentation.mul (Raw.turn_mem n i) ih

theorem pull_level (n : ℕ) (hlen : ∀ w ∈ W, w.length = d) :
    level X (d+1) ≤ LinearMap.ker (pull n W) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,rfl⟩
  change reading W (eval (Raw.turn n) (word X w)) = 0
  rw [eval_word]
  exact LinearMap.mem_ker.mp (reading_level hlen (down X hw (turn_depth n w)))

theorem reading_deep (hd : d ≤ 8) (hlen : ∀ w ∈ W, w.length = d)
    (a b : Free ℕ) {q : Free ℕ} (hq : q ∈ level X 9) :
    reading W (a * q * b) = 0 := by
  have hh (c : Free ℕ) : c ∈ level X 0 := by rw [all_words]; trivial
  have h₁ : a*q ∈ level X (0+9) := Presentation.mul (hh a) hq
  have h₂ : a*q*b ∈ level X (0+9+0) := Presentation.mul h₁ (hh b)
  exact LinearMap.mem_ker.mp (reading_level hlen (down X (by omega : d+1 ≤ 9) h₂))

theorem reading_congr (hd : d ≤ 8) (hlen : ∀ w ∈ W, w.length = d)
    (a b : Free ℕ) {p q : Free ℕ} (hp : p-q ∈ level X 9) :
    reading W (a * p * b) = reading W (a * q * b) := by
  have he := reading_deep hd hlen a b hp
  rwa [mul_sub,sub_mul,map_sub,sub_eq_zero] at he

theorem pull_ideal (n : ℕ) (hrel : Relations R n)
    (hd : d ≤ 8) (hlen : ∀ w ∈ W, w.length = d)
    (hs : ∀ s < 7, ∀ j < 5, cancel W (Raw.folded s j) d) :
    Presentation.ideal R ≤ LinearMap.ker (pull n W) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,p,b,hp,rfl⟩
  change reading W (eval (Raw.turn n) (a*p*b)) = 0
  rw [map_mul (eval (Raw.turn n)),map_mul (eval (Raw.turn n))]
  rcases hrel p hp with h|⟨s,h₁,j,h₂,h⟩
  · exact reading_deep hd hlen _ _ h
  rw [reading_congr hd hlen _ _ h]
  have hf : ∀ u ∈ Raw.folded s j, 4 ≤ u.length := by
    intro u hu
    exact (show 4 ≤ j+4 by omega).trans (Raw.length_folded hu).1
  exact (cancel_iff hlen hf).mp (hs s h₁ j h₂) _ _

theorem weighted_pullback_of_relation (n : ℕ) (hrel : Relations R n)
    (hd : d ≤ 8) (hlen : ∀ w ∈ W, w.length = d)
    (hres : ∀ w ∈ W, ∀ a ∈ w, a < 7)
    (hs : ∀ s < 7, ∀ j < 5, cancel W (Raw.folded s j) d) :
    ∃ l : Free (Fin 8) →ₗ[k] k, Presentation.ideal R ≤ LinearMap.ker l ∧
      level X (d+1) ≤ LinearMap.ker l ∧
      ∀ w : List ℕ, l (word (fun i => if i < 7 then Three.seq X n i else 0) w) =
        (W.count w : k) :=
  ⟨pull n W,pull_ideal n hrel hd hlen hs,pull_level n hlen,
    fun w => (pull_word n hres w).trans (reading_word W w)⟩

theorem pullback_of_relation (n : ℕ) (hrel : Relations R n)
    (hd : d ≤ 8) (hlen : ∀ w ∈ W, w.length = d) (hnd : W.Nodup)
    (hres : ∀ w ∈ W, ∀ a ∈ w, a < 7)
    (hs : ∀ s < 7, ∀ j < 5, cancel W (Raw.folded s j) d) :
    ∃ l : Free (Fin 8) →ₗ[k] k, Presentation.ideal R ≤ LinearMap.ker l ∧
      level X (d+1) ≤ LinearMap.ker l ∧
      ∀ w : List ℕ, l (word (fun i => if i < 7 then Three.seq X n i else 0) w) =
        if w ∈ W then 1 else 0 :=
  ⟨pull n W,pull_ideal n hrel hd hlen hs,pull_level n hlen,
    fun w => (pull_word n hres w).trans (reading_word_nodup hnd w)⟩

end
end UnitDistance.Ihara.Eight.Coordinate
