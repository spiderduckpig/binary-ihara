module

public import UnitDistance.Ihara.Eight.ConjugateBits

@[expose] public section

/-!
# Isolating the first coefficient of a module-valued series

A lower Taylor operator is zero before its next possible input bit.
If it vanishes from there on as well, conjugation removes that bit
from the support of the transformed series. When all lower masks
vanish, the selected mask isolates its first coefficient for two
successive half-periods.
-/
namespace UnitDistance.Ihara.Eight
open UnitDistance.Ihara.Three.Operators
open UnitDistance.BinaryTower.Slope (bit pc_coeff pc_zero)
open MulOpposite PowerSeries Finset
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section

variable {B V : Type} [Ring B] [AddCommGroup V] [Module B V] {x : ℕ → B} {z : ℕ → V}
    {W i k l n v : ℕ}

theorem act_below (A : PowerSeries Bᵐᵒᵖ) (hz : ∀ w < W, z w = 0) (hv : v < W) :
    act A z v = 0 := by
  rw [act_apply]
  refine sum_eq_zero (fun w hw => ?_)
  rw [mem_range] at hw
  rw [hz w (by omega),smul_zero]

theorem act_head (x : ℕ → B) (hz : ∀ w < W, z w = 0) :
    act (P x).val z W = z W := by
  rw [act_apply,sum_eq_single_of_mem W (mem_range.mpr (Nat.lt_succ_self _))]
  · rw [Nat.sub_self,P,pc_coeff,pc_zero,unop_one,one_smul]
  intro w hw hn
  rw [mem_range] at hw
  rw [hz w (by omega),smul_zero]

variable [CharP B 2]

theorem T_before (x : ℕ → B) (hz : ∀ w < W, z w = 0) (hW : 2^k ∣ W) (hl : l < k)
    (hv : v < W + 2^l) : T x (2^l) z v = 0 := by
  rw [T_conjugate]
  refine act_below _ ?_ hv
  intro w hw
  rw [mask_apply]
  by_cases hw' : w < W
  · rw [act_below _ hz hw',ite_self]
  rw [ite_eq_right (lower_bit_off hl hW (by omega) hw)]

theorem act_grid (hl : ∀ l < k, T x (2^l) z = 0) (hv : ¬ 2^k ∣ v) :
    act (P x).val z v = 0 := by
  obtain ⟨l,hl',hb⟩ := exists_lower_bit hv
  have he := act_T x (2^l) z
  rw [hl _ hl',map_zero] at he
  simpa only [mask_apply,ite_eq_left hb,Pi.zero_apply] using congrFun he.symm v

theorem module_twice (B : Type) [Ring B] [Module B V] [CharP B 2] (y : V) :
    y + y = 0 := by
  rw [← one_smul B y,← add_smul,UnitDistance.BinaryTower.Slope.twice,zero_smul]

theorem corrected_mask (x : ℕ → B) (z : ℕ → V) (i k : ℕ) :
    T x (2^k) z + (if k = i then z else 0) =
    act (P x).inv (mask (2^k) (act (P x).val z) +
      (if k = i then act (P x).val z else 0)) := by
  rw [T_conjugate,map_add]
  split
  · rw [← act_mul,(P x).val_inv,act_one]
  rw [map_zero]

theorem isolate_series (hz : ∀ w < W, z w = 0) (hW : 2^k ∣ W)
    (hb : bit (2^k) W ↔ k ≠ i) (hl : ∀ l < k, T x (2^l) z = 0)
    (hn : n < 2*2^k) :
    T x (2^k) z (W+n) + (if k = i then z (W+n) else 0) =
      unop (coeff n (P x).inv) • z W := by
  let G := act (P x).val z
  let y := mask (2^k) G + (if k = i then G else 0)
  have he : T x (2^k) z (W+n) + (if k = i then z (W+n) else 0) =
      act (P x).inv y (W+n) := by
    have h := congrFun (corrected_mask x z i k) (W+n)
    rw [Pi.add_apply] at h
    by_cases h' : k = i <;> simpa [y,G,h'] using h
  have hval (w : ℕ) :
      y w = (if bit (2^k) w then G w else 0) + (if k = i then G w else 0) := by
    unfold y
    rw [Pi.add_apply,mask_apply]
    split_ifs <;> rfl
  rw [he,act_apply,sum_eq_single_of_mem W (mem_range.mpr (by omega))]
  · rw [Nat.add_sub_cancel_left,hval,show G W = z W from act_head _ hz]
    simp only [hb]
    by_cases h : k = i <;> simp [h]
  intro w hw hw'
  rw [mem_range] at hw
  suffices h : y w = 0 by rw [h,smul_zero]
  rw [hval]
  by_cases h : w < W
  · rw [show G w = 0 from act_below _ hz h]
    simp
  by_cases hd : 2^k ∣ w
  · have he' : w = W + 2^k := by
      have h₁ : 2^k ∣ w-W := Nat.dvd_sub hd hW
      have h₂ := Nat.le_of_dvd (by omega : 0 < w-W) h₁
      by_contra! hh
      have h₃ := Nat.le_of_dvd (by omega : 0 < w-W-2^k) (Nat.dvd_sub h₁ dvd_rfl)
      omega
    rw [he']
    simp only [bit_toggle hW,hb]
    by_cases h' : k = i
    · simp [h',module_twice B]
    simp [h']
  rw [show G w = 0 from act_grid hl hd]
  simp

end
end UnitDistance.Ihara.Eight
