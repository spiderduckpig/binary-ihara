module

public import UnitDistance.Ihara.QuadChart
public import UnitDistance.Ihara.ResidueJet
public import UnitDistance.Ihara.LocalIntegral
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.Algebra.Algebra.ZMod

@[expose] public section

/-!
# Laurent series as the local models

We use the usual multiplicative valuation and the actual inclusion of
power series. The residue digits and the principal-parts lattice refer
to that same inclusion.
-/

namespace UnitDistance.Ihara.Series
open PowerSeries LaurentSeries WithZero
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {k : Type} [Field k]

abbrev inc (k : Type) [Field k] := algebraMap k⟦X⟧ k⸨X⸩
abbrev val (k : Type) [Field k] : Valuation k⸨X⸩ ℤᵐ⁰ := Valued.v
def param (k : Type) [Field k] := inc k X
def atZero (k : Type) [Field k] := Ideal.span ({X} : Set k⟦X⟧)

theorem atZero_iff (a : k⟦X⟧) : a ∈ atZero k ↔ constantCoeff a = 0 := by
  rw [atZero,Ideal.mem_span_singleton,X_dvd_iff]

theorem ker_constant : RingHom.ker (constantCoeff (R:=k)) = atZero k := by
  ext a
  rw [atZero_iff,RingHom.mem_ker]

theorem inc_inj : Function.Injective (inc k) := IsFractionRing.injective _ _

theorem param_ne (k : Type) [Field k] : param k ≠ 0 := by
  intro h
  exact X_ne_zero (inc_inj (h.trans (map_zero _).symm))

theorem val_param (k : Type) [Field k] : val k (param k) = exp (-1 : ℤ) := by
  have hv := valuation_X_pow k 1
  rw [pow_one,Nat.cast_one] at hv
  exact hv

theorem param_small (k : Type) [Field k] : val k (param k) < 1 := by
  rw [val_param,exp_lt_one_iff]
  norm_num

theorem val_le_param (f : k⟦X⟧) (n : ℕ) :
    val k (inc k f) ≤ val k (param k)^n ↔ X^n ∣ f := by
  change Valued.v (f : k⸨X⸩) ≤ Valued.v ((X : k⟦X⟧) : k⸨X⸩)^n ↔ _
  rw [← map_pow,valuation_X_pow k,intValuation_le_iff_coeff_lt_eq_zero k,X_pow_dvd_iff]

theorem integral (f : k⟦X⟧) : val k (inc k f) ≤ 1 := by
  simpa using (val_le_param f 0).mpr (by simp)

theorem integral_iff (z : k⸨X⸩) : val k z ≤ 1 ↔ ∃ f : k⟦X⟧, inc k f = z := by
  constructor
  · intro h
    obtain ⟨⟨f,⟨_,n,rfl⟩⟩,hf⟩ := IsLocalization.surj (Submonoid.powers (X : k⟦X⟧)) z
    change z * inc k (X^n) = inc k f at hf
    rw [map_pow] at hf
    have hv : val k (inc k f) ≤ val k (param k)^n := by
      rw [← hf,map_mul,map_pow]
      exact mul_le_of_le_one_left zero_le h
    obtain ⟨g,hg⟩ := (val_le_param f n).mp hv
    rw [hg,map_mul,map_pow,mul_comm z] at hf
    exact ⟨g,(mul_left_cancel₀ (pow_ne_zero n (param_ne k)) hf).symm⟩
  · rintro ⟨f,rfl⟩
    exact integral _

theorem value_unit {f : k⟦X⟧} (h : IsUnit f) : val k (inc k f) = 1 := by
  obtain ⟨g,hg⟩ := isUnit_iff_exists_inv.mp h
  refine le_antisymm (integral _) ?_
  have h0 : val k (inc k f * inc k g) ≤ val k (inc k f) := by
    rw [map_mul]
    exact mul_le_of_le_one_right zero_le (integral g)
  rwa [← map_mul,hg,map_one,map_one] at h0

theorem small_iff (f : k⟦X⟧) : val k (inc k f) < 1 ↔ constantCoeff f = 0 := by
  constructor
  · intro h
    by_contra he
    exact h.ne (value_unit (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr he)))
  · intro he
    have h := (val_le_param f 1).mpr (by rwa [pow_one,X_dvd_iff])
    rw [pow_one] at h
    exact h.trans_lt (param_small k)

theorem grid (x : k⸨X⸩) : Local.OnGrid (val k) (val k (param k)) x := by
  intro hx
  refine ⟨-log (val k x),?_⟩
  rw [val_param,← exp_zsmul,zsmul_eq_mul,Int.cast_id,neg_mul_neg,mul_one,
    exp_log ((val k).ne_zero_iff.mpr hx)]

/-- All scalar values are integral, including in arbitrary value groups. -/
theorem bit_le_one {F Γ : Type} [Field F] [Algebra (ZMod 2) F]
    [LinearOrderedCommGroupWithZero Γ] (ν : Valuation F Γ) (c : ZMod 2) :
    ν (algebraMap (ZMod 2) F c) ≤ 1 := by
  have h : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide +kernel
  rcases h c with rfl | rfl <;> simp

theorem transcendental_small {F Γ : Type} [Field F] [Algebra (ZMod 2) F]
    [LinearOrderedCommGroupWithZero Γ] (ν : Valuation F Γ)
    {x : F} (hx : x ≠ 0) (h : ν x < 1) : Transcendental (ZMod 2) x := by
  intro ha
  have h' := Chart.local_le_one ν (bit_le_one ν) ha.inv.isIntegral
  have hv : ν (x⁻¹*x) ≤ ν x := by
    rw [map_mul]
    exact mul_le_of_le_one_left zero_le h'
  rw [inv_mul_cancel₀ hx,map_one] at hv
  exact h.not_ge hv

end
end UnitDistance.Ihara.Series
