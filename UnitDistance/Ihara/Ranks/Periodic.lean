module

public import UnitDistance.Ihara.Ranks.Raw

@[expose] public section

/-! Folding the periodic Frobenius translates of a derivative equation.
The congruences take place before differentiation in the free algebra. -/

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


theorem equation_mem (d r s : ℕ) (ha : label C L j m) :
    equation d X (2^r) L s j m ∈ level X (weight j m) :=
  scale_depth (orb_weight X (2^r)) s ha

theorem translate_degree (hf : Filtered F) (hx : ∀ i, x i ∈ F 1)
    (ha : label C L j m) (r s : ℕ) (i : Fin (d+2)) :
    translate d L r x s j m i ∈ F (weight j m - 1) := by
  have hh := equation_mem d r s ha
  have hw := at_least_two ha
  exact hf.D_mem hx (n:=weight j m - 1)
    (by rwa [show weight j m - 1 + 1 = weight j m by omega]) i

theorem translate_turn (hf : Filtered F) (hl : F L = ⊥)
    (hx : ∀ i, x i ∈ F 1) (hr : L < 2^r)
    (h0 : ∀ p ∈ constraints d C L (2^r), eval x p = 0)
    (ha : label C L j m) (s : ℕ) (i : Fin (d+2)) :
    translate d L r x (s+(d+1)) j m i =
      clock x ^ (2^r-1) * translate d L r x s j m i := by
  have he := h0 _ (.inr ⟨s,j,m,ha,rfl⟩)
  have hp := down X ((show 1 ≤ 2 by decide).trans (at_least_two ha)) (equation_mem d r s ha)
  have hu : eval (0 : Fin (d+2) → ZMod 2) (clock X) = 1 := by simp [clock]
  have hu' : eval x (clock X) = clock x := by simp [clock]
  rw [translate,translate,hf.D_eq hl hx (turn_free d hr s j m),D_mul,map_mul,he,mul_zero,
    zero_mul,zero_add,hu,one_smul,D_product _ _ hp,map_pow,hu']

theorem translate_shift (hf : Filtered F) (hl : F L = ⊥)
    (hx : ∀ i, x i ∈ F 1) (hr : L < 2^r)
    (h0 : ∀ p ∈ constraints d C L (2^r), eval x p = 0)
    (ha : label C L j m) (s a : ℕ) (i : Fin (d+2)) :
    translate d L r x (s+a*(d+1)) j m i =
      (clock x ^ (2^r-1))^a * translate d L r x s j m i := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,translate_turn hf hl hx hr h0 ha,ih,pow_succ',mul_assoc]

theorem translate_mod (hf : Filtered F) (hl : F L = ⊥)
    (hx : ∀ i, x i ∈ F 1) (hr : L < 2^r)
    (h0 : ∀ p ∈ constraints d C L (2^r), eval x p = 0)
    (ha : label C L j m) (s : ℕ) (i : Fin (d+2)) :
    translate d L r x s j m i =
      (clock x ^ (2^r-1))^(s/(d+1)) * translate d L r x (s%(d+1)) j m i := by
  have h := translate_shift hf hl hx hr h0 ha (s%(d+1)) (s/(d+1)) i
  rw [Nat.mul_comm (s/(d+1)),Nat.mod_add_div] at h
  exact h

theorem clock_unit (hf : Filtered F) (hx : ∀ i, x i ∈ F 1) (n : ℕ) :
    clock x ^ n - 1 ∈ F 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,clock,mul_add,mul_one,add_sub_right_comm]
    exact Submodule.add_mem _ ih (hf.mul (i:=0) (j:=1) (hf.any _) (hx _))

variable {S : Finset (ℕ × ℕ)}

theorem raw_rows (hf : Filtered F) (hl : F L = ⊥)
    (hx : ∀ i, x i ∈ F 1) (hr : L < 2^r)
    (h0 : ∀ p ∈ constraints d C L (2^r), eval x p = 0)
    (hS : ∀ j m, (j,m) ∈ S ↔ label C L j m) :
    raw K x (constraints d C L (2^r)) = translates K d L r x S := by
  apply le_antisymm
  · refine iSup_le fun p => iSup_le fun h => ?_
    rcases h with hp | ⟨s,j,m,ha,rfl⟩
    · rw [hf.D_zero hl hx hp]; exact bot_le
    have hh := row_factor (K:=K) (translate_mod hf hl hx hr h0 ha s)
    apply hh.trans
    unfold translates
    refine le_iSup_of_le (⟨s%(d+1),Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (d+1)) ?_
    exact le_iSup_of_le (j,m) (le_iSup_of_le ((hS j m).mpr ha) le_rfl)
  · refine iSup_le fun s => iSup_le fun p => iSup_le fun hp => ?_
    have ha := (hS p.1 p.2).mp hp
    exact le_iSup_of_le (equation d X (2^r) L s.val p.1 p.2)
      (le_iSup_of_le (show _ ∈ constraints d C L (2^r) from
        .inr ⟨s.val,p.1,p.2,ha,rfl⟩) le_rfl)

end
end UnitDistance.Ihara.Ranks

