module

public import UnitDistance.Ihara.Ranks.Precision

@[expose] public section

/-! The high precision lifted rows used for PBW counting are the same
rows as the low precision relations used for the derivation calculation
once both are evaluated in the global filtered algebra. -/

namespace UnitDistance.Ihara.Ranks
open Module Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open UnitDistance.BinaryTower Presentation
open Presentation.Cycling (equation constraints idx orbit clock orb_weight)
open Slope
open Slope.Weights (shiftLetters)
variable {B : Type} [Ring B] [Algebra (ZMod 2) B] {K : Type} [Field K] [Algebra K B]
variable {F : ℕ → Submodule K B}
variable {d L r j m : ℕ} {C : Cut} {x : Fin (d+2) → B}


section Maps
variable {A ι : Type} [Ring A] [Algebra (ZMod 2) A]

omit [Algebra (ZMod 2) A] [Algebra (ZMod 2) B] in
theorem map_last (ρ : A →+* B) (z : ι → A) (w : List ι) (i : ι) :
    last (ρ ∘ z) w i = ρ (last z w i) := by
  induction w with
  | nil => simp [last]
  | cons a w ih =>
    by_cases hw : w = []
    · subst w
      by_cases hi : i = a <;> simp [last,hi]
    simp [last,hw,ih]

theorem map_D (ρ : A →+* B) (z : ι → A) (p : Free ι) :
    D (ρ ∘ z) p = ρ ∘ D z p := by
  have hp : p ∈ level X 0 := by rw [all_words]; trivial
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨w,_,rfl⟩ := hp
    rw [D_word,D_word]
    exact funext (map_last ρ z w)
  | zero => funext i; simp
  | add a b _ _ ha hb => funext i; simp [ha,hb]
  | smul c a _ ha =>
    rcases (by decide : ∀ c : ZMod 2, c=0 ∨ c=1) c with rfl|rfl
    · funext i; simp
    · rwa [one_smul]
end Maps

def column (d L r : ℕ) (x : Fin (d+2) → B) {S : Finset (ℕ × ℕ)}
    (c : Fin (d+1) × ↥S) :=
  translate d L r x c.1.val c.2.val.1 c.2.val.2

theorem columns_eq (K : Type) [Field K] [Algebra K B] (d L r : ℕ)
    (x : Fin (d+2) → B) (S : Finset (ℕ × ℕ)) :
    translates K d L r x S = ⨆ c : Fin (d+1) × ↥S, row K (column d L r x c) := by
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun p => iSup_le fun hp => ?_
    exact le_iSup_of_le (i,(⟨p,hp⟩ : ↥S)) le_rfl
  · refine iSup_le fun c => le_iSup_of_le c.1 ?_
    exact le_iSup_of_le c.2.val (le_iSup_of_le c.2.property le_rfl)

variable {S : Finset (ℕ × ℕ)} {N : ℕ}

theorem eval_larger (hf : Filtered F) (hn : F N = ⊥) (hx : ∀ i, x i ∈ F 1)
    (hL : N ≤ L) (h0 : ∀ p ∈ constraints d C N (2^r), eval x p = 0) :
    ∀ p ∈ constraints d C L (2^r), eval x p = 0 := by
  rintro p (hp|⟨s,j,m,ha,rfl⟩)
  · have h := hf.eval_mem hx (down X (Nat.succ_le_succ hL) hp)
    rw [show F (N+1) = ⊥ from le_bot_iff.mp ((hf.anti (Nat.le_succ N)).trans hn.le),
      Submodule.mem_bot] at h
    exact h
  by_cases hb : label C N j m
  · rw [hf.eval_eq hn hx (down X (Nat.le_succ N)
      (adapt_free d (2^r) hL (label_pos ha) s j))]
    exact h0 _ (.inr ⟨L-N+s,j,m,hb,rfl⟩)
  have hh := hf.eval_mem hx (down X ((Nat.le_succ N).trans (deep_label ha hb))
    (equation_mem d r s ha))
  rwa [hn,Submodule.mem_bot] at hh

theorem raw_columns (hf : Filtered F) (hn : F N = ⊥) (hx : ∀ i, x i ∈ F 1)
    (hL : N ≤ L) (hr : L < 2^r) (h0 : ∀ p ∈ constraints d C N (2^r), eval x p = 0)
    (hS : ∀ j m, (j,m) ∈ S ↔ label C L j m) :
    raw K x (constraints d C N (2^r)) = ⨆ c : Fin (d+1) × ↥S, row K (column d L r x c) := by
  have hL' := le_bot_iff.mp ((hf.anti hL).trans hn.le)
  rw [← raw_precision hf hn hx hL (hL.trans_lt hr) h0,
    raw_rows hf hL' hx hr (eval_larger hf hn hx hL h0) hS,columns_eq]

theorem image_rows {A : Type} [Ring A] [Algebra (ZMod 2) A] [Algebra K A]
    (ρ : A →ₐ[K] B) {z : Fin (d+2) → A} (hz : ∀ i, ρ (z i) = x i)
    (hf : Filtered F) (hn : F N = ⊥) (hx : ∀ i, x i ∈ F 1)
    (hL : N ≤ L) (hr : L < 2^r) (h0 : ∀ p ∈ constraints d C N (2^r), eval x p = 0)
    (hS : ∀ j m, (j,m) ∈ S ↔ label C L j m) :
    (⨆ p ∈ constraints d C N (2^r), row K (D x p)) =
      ⨆ c : Fin (d+1) × ↥S, row K (ρ ∘ column d L r z c) := by
  refine (raw_columns hf hn hx hL hr h0 hS).trans ?_
  apply iSup_congr
  intro c
  have he : ρ.toRingHom ∘ z = x := funext hz
  apply congrArg (row K)
  rw [column,translate,← he,map_D]
  rfl

end
end UnitDistance.Ihara.Ranks

