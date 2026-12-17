module

public import UnitDistance.BinaryTower.InertiaTime

@[expose] public section

/-! A ring generator detects the uniformizer direction after subtracting
its residue-field Frobenius. This works with mixed inertia and residue
degree, avoiding a separate passage to the maximal unramified field. -/
namespace UnitDistance.BinaryTower.Ramification.Local
open RamificationTheory.HilbertRamification.Higher
open RamificationTheory.HilbertRamification
open ValuationTheory.DiscreteValuationField IsDiscreteValuationRing
set_option autoImplicit false
set_option maxHeartbeats 1010000
noncomputable section

variable {K E : Type} [Field K] [Field E] [Algebra K E]
    {base : DVF.{0,0} K} {target : DVF.{0,0} E}
    [base.valuation.HasExtension target.valuation]
    [FiniteDimensional K E] [IsGalois K E]
    [Algebra.IsSeparable base.residueField target.residueField]
    (h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      base target)

local notation "O" => target.valuationSubring
local notation "A" => base.valuationSubring
local notation "𝔪" => target.maximalIdeal
local notation "e" => Nat.card (lowerRamificationGroup h 0)

theorem frob_integer {n : ℕ} (hf : ∀ x : target.residueField, x^(2^n) = x) (a : O) :
    a^(2^n) - a ∈ 𝔪 := by
  rw [← target.residue_eq_zero_iff,map_sub,map_pow,hf,sub_self]

theorem frob_base {n : ℕ} (hf : ∀ x : target.residueField, x^(2^n) = x)
    (he : 1 < e) (a : A) : (algebraMap A O a)^(2^n) - algebraMap A O a ∈ 𝔪^2 := by
  have ht : a^(2^n) - a ∈ base.maximalIdeal := by
    apply (base.residue_eq_zero_iff _).mp
    apply (algebraMap base.residueField target.residueField).injective
    rw [map_sub,map_pow,map_sub,map_pow,hf,sub_self,map_zero]
  obtain ⟨t,hπ⟩ := exists_irreducible A
  rw [show base.maximalIdeal = _ from hπ.maximalIdeal_eq,Ideal.mem_span_singleton] at ht
  obtain ⟨b,hb⟩ := ht
  rw [← map_pow,← map_sub,hb,map_mul]
  apply Ideal.mul_mem_right
  rw [mem_maximalIdeal_pow_iff_addVal_ge,time_order h hπ]
  exact_mod_cast (show 2 ≤ e by omega)

theorem frob_generator [CharP E 2] {n : ℕ} (hn : 0 < n)
    (hf : ∀ x : target.residueField, x^(2^n) = x)
    (he : 1 < e) {a : O} (ha : Algebra.adjoin A {a} = ⊤) :
    addVal O (a^(2^n)-a) = 1 := by
  have hm : a^(2^n)-a ∈ 𝔪 := frob_integer hf a
  have h₁ : (1 : ℕ∞) ≤ addVal O (a^(2^n)-a) := by
    simpa using (mem_maximalIdeal_pow_iff_addVal_ge (a^(2^n)-a) 1).mp (by simpa using hm)
  apply le_antisymm _ h₁
  by_contra! hs
  have h₂ : a^(2^n)-a ∈ 𝔪^2 := by
    rw [mem_maximalIdeal_pow_iff_addVal_ge]
    by_cases ht : addVal O (a^(2^n)-a) = ⊤
    · rw [ht]; exact le_top
    obtain ⟨v,hv⟩ := ENat.ne_top_iff_exists.mp ht
    rw [← hv] at hs ⊢
    have hh : (1:ℕ) < v := by exact_mod_cast hs
    exact_mod_cast (show 2 ≤ v by omega)
  have hfix (z : O) : z^(2^n) - z ∈ 𝔪^2 := by
    have hz : z ∈ Algebra.adjoin A ({a} : Set O) := by rw [ha]; exact Algebra.mem_top
    refine Algebra.adjoin_induction (p:=fun w _ => w^(2^n)-w ∈ 𝔪^2) ?_
      (frob_base h hf he) ?_ ?_ hz
    · rintro _ rfl; exact h₂
    · intro b c _ _ hb hc
      rw [add_pow_char_pow (p:=2),add_sub_add_comm]
      exact Ideal.add_mem _ hb hc
    · intro b c _ _ hb hc
      rw [mul_pow,show b^(2^n)*c^(2^n)-b*c =
          (b^(2^n)-b)*c^(2^n) + b*(c^(2^n)-c) by ring]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hb) (Ideal.mul_mem_left _ _ hc)
  obtain ⟨w,hw⟩ := target.exists_uniformizer
  have ht : w^(2^n) ∈ 𝔪^2 := by
    have hu : 1 < (2:ℕ)^n := one_lt_pow₀ (by decide) hn.ne'
    exact Ideal.pow_le_pow_right (show 2 ≤ 2^n by omega)
      (Ideal.pow_mem_pow (target.uniformizer_mem_maximalIdeal hw) _)
  have hx := Ideal.sub_mem (𝔪^2) ht (hfix w)
  rw [sub_sub_cancel] at hx
  exact target.uniformizer_not_mem_maximalIdeal_sq hw hx

end
end UnitDistance.BinaryTower.Ramification.Local
