module

public import UnitDistance.BinaryTower.OrbitLetters

@[expose] public section

/-! Only six consecutive translates are needed at each label. The offset
is chosen so the distinguished Taylor order is a complete period
followed by the desired position. -/
namespace UnitDistance.BinaryTower.Presentation
open Module Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Slope (Weights Anchors atScale)
open Slope.Weights (shiftLetters)

namespace Seven
variable {R S : Type} [Ring R] [Ring S] {L H r : ℕ} {C : Cut}

def offset (H L j : ℕ) := (6*H-1)*(L+j)
def equation (x : Fin 7 → R) (H L : ℕ) (s : Fin 6) (j m : ℕ) :=
  atScale (shiftLetters (orbit H x) (offset H L j+s.val)) L j m

theorem map_eq (f : R →+* S) (x : Fin 7 → R) (s : Fin 6) (j m : ℕ) :
    f (equation x H L s j m) = equation (f ∘ x) H L s j m := by
  rw [equation,scale_map,mapped]; rfl

theorem degree [Algebra k R] (x : Fin 7 → R) (s : Fin 6) {j m : ℕ}
    (hl : label C L j m) : equation x H L s j m ∈ level x (weight j m) :=
  scale_depth (orb_weight x H) _ hl

variable {x : Fin 7 → R} (hh : 0 < H) (hc : clock x ^ H = 1)
include hh hc

theorem turn_scale (i j m : ℕ) :
    atScale (shiftLetters (orbit H x) (i+6)) L j m =
      rotate hh hc (atScale (shiftLetters (orbit H x) i) L j m) := by
  rw [scale_map]
  have he : shiftLetters (orbit H x) (i+6) =
      shiftLetters (rotate hh hc ∘ orbit H x) i := by
    funext t
    rw [shiftLetters,shiftLetters,← add_assoc,turn hh hc]
    rfl
  rw [he]

theorem same_zero (j m : ℕ) {i v : ℕ} (h : i%6=v%6) :
    atScale (shiftLetters (orbit H x) i) L j m = 0 ↔
      atScale (shiftLetters (orbit H x) v) L j m = 0 := by
  let P := fun i => atScale (shiftLetters (orbit H x) i) L j m = 0
  have hp (a : ℕ) : P (a+6) ↔ P a := by
    unfold P
    rw [turn_scale hh hc,← map_zero (rotate hh hc), (rotate_inj hh hc).eq_iff,map_zero]
  have hr (a : ℕ) : P a ↔ P (a%6) := by
    induction a using Nat.strong_induction_on with
    | h a ih =>
      by_cases ha : a < 6
      · rw [Nat.mod_eq_of_lt ha]
      have hv := hp (a-6)
      rw [Nat.sub_add_cancel (by omega)] at hv
      exact hv.trans ((ih _ (by omega : a-6 < a)).trans (by rw [show (a-6)%6=a%6 by omega]))
  exact (hr i).trans (by rw [h]; exact (hr v).symm)

theorem all (h : ∀ (s : Fin 6) j m, label C L j m → equation x H L s j m = 0) :
    Anchors C (orbit H x) L := by
  rw [law]
  intro i j m hl
  let d := offset H L j
  let s : Fin 6 := ⟨(i+5*d)%6,by omega⟩
  have hi : i%6=(d+s.val)%6 := by dsimp only [s]; omega
  exact (same_zero hh hc _ _ hi).mpr (h s _ _ hl)

omit hh hc in
theorem selected (h : Anchors C (orbit H x) L) (s : Fin 6) {j m : ℕ} (hl : label C L j m) :
    equation x H L s j m = 0 :=
  (law _ _ _).mp h _ _ _ hl

end Seven

end
end UnitDistance.BinaryTower.Presentation
