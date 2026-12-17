module

public import UnitDistance.BinaryTower.GeneratorMap
public import UnitDistance.BinaryTower.UpperAt

@[expose] public section

/-! The product of differences at every point of a bounded orbit
divides the cube of a base uniformizer, uniformly in the degree. -/
namespace UnitDistance.BinaryTower.Ramification.Compare
open ValuationTheory IsDiscreteValuationRing IsLocalRing Finset
set_option autoImplicit false
set_option maxHeartbeats 1090000
noncomputable section

theorem off_action {R H : Type} [CommRing R] [Group H] [Fintype H] [DecidableEq H]
    (u : H → R ≃+* R) (hu : ∀ h k a, u (h*k) a = u h (u k a)) (a : R) (g : H) :
    u g (off (fun h => u h a) 1) = off (fun h => u h a) g := by
  rw [off,off,map_prod]
  apply prod_bij (fun i _ => g*i)
  · intro i hi
    exact mem_erase.mpr ⟨by simpa using (mem_erase.mp hi).1,mem_univ _⟩
  · intro i _ j _ he; exact mul_left_cancel he
  · intro i hi
    exact ⟨g⁻¹*i,mem_erase.mpr ⟨by simpa [inv_mul_eq_one] using (mem_erase.mp hi).1.symm,
      mem_univ _⟩,mul_inv_cancel_left _ _⟩
  · intro i _; rw [map_sub,← hu,← hu,mul_one]

theorem order_product {R I : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (s : Finset I) (x : I → R) :
    addVal R (∏ i ∈ s, x i) = ∑ i ∈ s, addVal R (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,addVal_one,sum_empty]
  | @insert i s hi ih => rw [prod_insert hi,addVal_mul,ih,sum_insert hi]

open RamificationTheory.HilbertRamification.Higher RamificationTheory.HilbertRamification
open ValuationTheory.DiscreteValuationField UnitDistance.MixedTower.Local
open scoped Classical

variable {K E : Type} [Field K] [Field E] [Algebra K E]
    {base : DVF.{0,0} K} {target : DVF.{0,0} E}
    [base.valuation.HasExtension target.valuation]
    [FiniteDimensional K E] [IsGalois K E]
    [Algebra.IsSeparable base.residueField target.residueField]
    (h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      base target)

local instance : Fintype Gal(E/K) := Fintype.ofFinite _
local notation "O" => target.valuationSubring
local notation "A" => base.valuationSubring
local notation "G" => Gal(E/K)
local notation "I₀" => lowerRamificationGroup h 0
local notation "a₀" => chosenRamificationGeneratorOfUniqueExtension h
local notation "g₀" => valuationSubringAutOfUniqueExtension h
local notation "i₀" => intrinsicRamificationNumberOfUniqueExtension h

local notation "ψ" => inverseHerbrandFunctionOfUniqueExtension h
local notation "U" => upperRamificationGroupOfUniqueExtension h
local notation "roots₀" => (fun g : G => g₀ g a₀)

theorem off_order (g : G) : addVal O (off roots₀ g) = hilbertSum h := by
  rw [← off_action g₀ (fun _ _ _ => rfl),addVal_ringEquiv]
  unfold hilbertSum
  rw [off,order_product,← add_sum_erase _ (fun σ => (i₀ σ).toNat) (mem_univ (1:G))]
  simp only [intrinsicRamificationNumberOfUniqueExtension_one,ENat.toNat_top,zero_add,
    Nat.cast_sum]
  refine sum_congr rfl ?_
  intro σ hσ
  rw [← Local.finite_number h (mem_erase.mp hσ).1,
    valuationSubringAutOfUniqueExtension_one_apply,(addVal O).map_sub_swap]
  rfl

theorem off_cube (hc : ∀ r : ℝ, 2 < r → U r = ⊥) {t : A} (ht : Irreducible t) (g : G) :
    off roots₀ g ∣ (algebraMap A O t)^3 := by
  have hh := hilbertSum_of_after_bot h (by norm_num : (0:ℝ) ≤ 2) hc
  have hb : (hilbertSum h:ℝ) ≤ 3*Nat.card I₀ := by linarith [psi_nonneg h (by norm_num : (0:ℝ) ≤ 2)]
  rw [← addVal_le_iff_dvd,off_order,addVal_pow,Local.time_order h ht,nsmul_eq_mul]
  exact_mod_cast (show hilbertSum h ≤ 3*Nat.card I₀ by exact_mod_cast hb)

theorem orbit_injective : Function.Injective roots₀ := by
  apply labels_injective
  intro g
  rw [ne_eq,← addVal_eq_top_iff,off_order]
  exact ENat.natCast_ne_top _

end
end UnitDistance.BinaryTower.Ramification.Compare
