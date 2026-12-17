module

public import UnitDistance.Ihara.Three.Columns

@[expose] public section

/-!
# Images of reversed constraints at a higher precision

The same cut is used at both precisions. High labels absent at precision N
lie in level N+1, and surviving labels translate by L−N. Whole rotations
do not change the row span, so every low translate is represented.
-/

namespace UnitDistance.Ihara.Three
open UnitDistance.BinaryTower.Presentation (Free X eval down)
open UnitDistance.BinaryTower.Presentation.Cycling (equation)
open Ranks (Filtered row D raw map_D)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {B K : Type} [Field K] [Ring B] [Algebra K B] [Algebra (ZMod 2) B]
    {F : ℕ → Submodule K B} {C : High.Cut} {d L r N : ℕ} {x : Fin (d+2) → B}

/-- The comparison in the target algebra needs a clock period bound
only at the lower precision. -/
theorem raw_precision (hf : Filtered F) (hn : F N = ⊥) (hx : ∀ i, x i ∈ F 1)
    (hL : N ≤ L) (hr : N < 2^r) (h0 : ∀ p ∈ constraints d C N (2^r), eval x p = 0) :
    raw K x (constraints d C N (2^r)) = raw K x (constraints d C L (2^r)) := by
  apply le_antisymm
  · refine iSup_le fun p => iSup_le fun hp => ?_
    obtain ⟨q,hq,rfl⟩ := hp
    rcases hq with h | ⟨s,j,m,ha,rfl⟩
    · rw [hf.D_zero hn hx (rev_level h)]
      exact bot_le
    let w := s + L*(d+1) - (L-N)
    have hw : L-N+w = s + L*(d+1) := by
      have hh : L ≤ L * (d+1) := Nat.le_mul_of_pos_right L (Nat.succ_pos d)
      unfold w
      omega
    have hb := High.label_mono hL ha
    have he := translate_adapt hf hn hx hL hb w r
    rw [hw] at he
    change row K (translate d N r x s j m) ≤ _
    rw [← row_shift_eq hf hn hx hr h0 ha s L,← he]
    exact le_iSup_of_le (rev (equation d X (2^r) L w j m))
      (le_iSup_of_le (show _ ∈ constraints d C L (2^r) from
        ⟨_,.inr ⟨w,j,m,hb,rfl⟩,rfl⟩) le_rfl)
  · refine iSup_le fun p => iSup_le fun hp => ?_
    obtain ⟨q,hq,rfl⟩ := hp
    rcases hq with h | ⟨s,j,m,ha,rfl⟩
    · rw [hf.D_zero hn hx (rev_level (down X (Nat.succ_le_succ hL) h))]
      exact bot_le
    by_cases hb : High.label C N j m
    · change row K (translate d L r x s j m) ≤ _
      rw [translate_adapt hf hn hx hL ha]
      exact le_iSup_of_le (rev (equation d X (2^r) N (L-N+s) j m))
        (le_iSup_of_le (show _ ∈ constraints d C N (2^r) from
          ⟨_,.inr ⟨L-N+s,j,m,hb,rfl⟩,rfl⟩) le_rfl)
    have h := down X (High.deep_label ha hb) (High.equation_mem d r s ha)
    rw [hf.D_zero hn hx (rev_level h)]
    exact bot_le

/-- Derivatives of high constraints computed on arbitrary lifts of the
letters have exactly the required low-precision image. -/
theorem raw_image {A : Type} [Ring A] [Algebra (ZMod 2) A] [Algebra K A]
    (ρ : A →ₐ[K] B) {z : Fin (d+2) → A} (hz : ∀ i, ρ (z i) = x i)
    (hf : Filtered F) (hn : F N = ⊥) (hx : ∀ i, x i ∈ F 1)
    (hL : N ≤ L) (hr : L < 2^r) (h0 : ∀ p ∈ constraints d C N (2^r), eval x p = 0) :
    (⨆ p ∈ constraints d C N (2^r), row K (D x p)) =
      ⨆ p : ↥(constraints d C L (2^r)), row K (ρ ∘ D z p.val) := by
  change raw K x (constraints d C N (2^r)) = _
  rw [raw_precision hf hn hx hL (hL.trans_lt hr) h0]
  have he : ρ.toRingHom ∘ z = x := funext hz
  have hd (p : Free (Fin (d+2))) : D x p = ρ ∘ D z p := by
    rw [← he,map_D]
    rfl
  apply le_antisymm
  · refine iSup_le fun p => iSup_le fun hp => ?_
    rw [hd]
    exact le_iSup_of_le (⟨p,hp⟩ : ↥(constraints d C L (2^r))) le_rfl
  · refine iSup_le fun p => ?_
    rw [← hd]
    exact le_iSup_of_le p.val (le_iSup_of_le p.property le_rfl)

end
end UnitDistance.Ihara.Three
