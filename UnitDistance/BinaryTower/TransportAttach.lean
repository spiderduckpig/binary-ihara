module

public import UnitDistance.BinaryTower.TransportPole
public import UnitDistance.BinaryTower.TransportCover

@[expose] public section

/-! Attach the auxiliary field of test roots to the mixed comparison
and retain all tests in the marked-descent format. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section


open UnitDistance.MixedTower.Local
open LocalFieldTheory RamificationTheory RamificationTheory.LocalField
open RamificationTheory.HilbertRamification.Higher
open RamificationTheory.DiscreteValuationField
open scoped ValuativeRel
open Finset
open ValuationTheory.DiscreteValuationField

open ValuationTheory.DiscreteValuationField.ValuedExtension
open IsLocalRing IsDiscreteValuationRing

variable {E B P X : Type} [Field E] [Field B] [Fintype B] [Group P]
    [CharP E 2] [CharP B 2] (T : CompleteDVF.{0,0} E) {n : ℕ}
local notation "S" => T.valuationSubring

variable (F C D K N : Type) [Field F] [Field C] [Field D] [Field K] [Field N]
    [Algebra F C] [Algebra C D] [Algebra F D] [IsScalarTower F C D]
    [Algebra F K] [Algebra K N]
    [FiniteDimensional F K] [FiniteDimensional K N] [IsGalois K N]
    [FiniteDimensional F C] [FiniteDimensional F D] [IsGalois F C] [CharZero F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel C] [TopologicalSpace C] [IsNonarchimedeanLocalField C]
    [Valuation.HasExtension (ValuativeRel.valuation F) (ValuativeRel.valuation K)]
    [Valuation.HasExtension (ValuativeRel.valuation F) (ValuativeRel.valuation C)]

local notation "L" => localCompleteDVF K
local notation "A" => CompleteDVF.valuationSubring (localCompleteDVF C)
local notation "V" => chosenLocalExtensionCompleteDVF K N
local notation "R" => CompleteDVF.valuationSubring V
local notation "e₁" => ramificationIndex (CompleteDVF.toDVF L) (CompleteDVF.toDVF V)
local notation "m" => 4*e₁
local notation "hN" => chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension K N
local notation "σ" => valuationSubringAutOfUniqueExtension hN
local notation "p" => algebraMap (CompleteDVF.valuationSubring L) R

def tests (r : X → D) : Option X → D
  | none => 0
  | some x => r x

def fixes_finite (V₀ : Type) [CommRing V₀] (g : V₀ ≃+* V₀) : Prop :=
  ∀ (U : Type) [Field U] [Fintype U] (b : U →+* V₀), ∀ y, g (b y) = b y

def detects (a : X → A) (n : ℕ) (c : B →+* S) (γ : P → S ≃+* S) (α : P → B)
    (v : B ≃+* ResidueField A) : Option X → P → Prop
  | none, g => fixes_finite S (γ g)
  | some x, g => trace n (readDigit v (a x) * α g ^8) = 0

theorem attach {π : (CompleteDVF.valuationSubring L)} {z : ℝ}
    (hp : Irreducible π) (h8 : π^8 = 2)
    (hn : 3 ≤ n) (hB : Fintype.card B = 2^n) (hu : Irreducible (2:A))
    (hcard : Nat.card (ResidueField A) = Fintype.card B)
    (h0 : localUpperRamificationGroup F C 0 = ⊥)
    {t : S} {c : B →+* S} {γ : P → S ≃+* S} {α : P → B}
    (H : Pole T n t c γ α)
    {f : Gal(N/K) →* P} {φ : S →+* CutRing R m} (ht : φ t = red m (p π))
    (hφ : ∀ g w, through m (σ g) (φ w) = φ (γ (f g) w))
    (hf : Function.Surjective f)
    (hb : ∀ t : ℝ, z < t → ∀ g ∈ localUpperRamificationGroup K N t, f g = 1)
    {u a : X → A} {r : X → D}
    (hunit : ∀ x, IsUnit (u x)) (ha : ∀ x, u x ^86955 = 1 + 2*a x)
    (hr : ∀ x, r x ^2 = algebraMap C D (u x:C)) :
    ∃ v : B ≃+* ResidueField A, Marked K F (tests D r) (detects T C a n c γ α v) z := by
  let : Algebra F N := ((algebraMap K N).comp (algebraMap F K)).toAlgebra
  let : IsScalarTower F K N := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : FiniteDimensional F N := FiniteDimensional.trans F K N
  obtain ⟨M,hM,hAM,hfin,hgal,⟨i⟩,⟨j⟩⟩ := common_cover F N D
  let : CharZero M := charZero_of_injective_algebraMap (algebraMap F M).injective
  let : Algebra N M := i.toRingHom.toAlgebra
  let : IsScalarTower F N M := IsScalarTower.of_algebraMap_eq (fun a => (i.commutes a).symm)
  let : Algebra K M := ((algebraMap N M).comp (algebraMap K N)).toAlgebra
  let : IsScalarTower K N M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower F K M := IsScalarTower.of_algebraMap_eq (fun a =>
    IsScalarTower.algebraMap_apply F N M a)
  let : Algebra D M := j.toRingHom.toAlgebra
  let : IsScalarTower F D M := IsScalarTower.of_algebraMap_eq (fun a => (j.commutes a).symm)
  let : Algebra C M := ((algebraMap D M).comp (algebraMap C D)).toAlgebra
  let : IsScalarTower C D M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower F C M := IsScalarTower.of_algebraMap_eq (fun a => by
    rw [IsScalarTower.algebraMap_apply F D M,IsScalarTower.algebraMap_apply F C D]
    rfl)
  let : FiniteDimensional K M := FiniteDimensional.right F K M
  let : IsGalois K M := IsGalois.tower_top_of_isGalois F K M
  let U := chosenLocalExtensionCompleteDVF K M
  let W := U.valuationSubring
  let J := localCompleteDVF F
  let I := localCompleteDVF C
  let : J.valuation.HasExtension (localCompleteDVF K).valuation :=
    localCompleteDVFValuation_hasExtension F K
  let : J.valuation.HasExtension I.valuation := localCompleteDVFValuation_hasExtension F C
  let : J.valuation.HasExtension U.valuation := extend_trans J L U
  let : I.valuation.HasExtension U.valuation := extend_right J I U
  let : (chosenLocalExtensionCompleteDVF K N).valuation.HasExtension U.valuation :=
    extend_right L V U
  let : IsLocalHom (algebraMap A W) := integer_local I U
  let : IsLocalHom (algebraMap R W) := integer_local V U
  have he : 0 < e₁ := by
    have hd : 0 < Module.finrank K N := Module.finrank_pos
    rw [degree_formula L V] at hd
    exact Nat.pos_of_mul_pos_right hd
  obtain ⟨v,hv⟩ := match_residues (algebraMap R W) (algebraMap A W) φ c (by omega) hcard
  refine ⟨v,M,inferInstance,inferInstance,inferInstance,inferInstance,algebraMap D M,
    fun b => ?_, f.comp (res K N M), hf.comp (AlgEquiv.restrictNormalHom_surjective M),?_,?_⟩
  · rw [← IsScalarTower.algebraMap_apply F D M,← IsScalarTower.algebraMap_apply F K M]
  · intro s hs g hg
    apply hb s hs
    rw [← upper_restrict K N M s]
    exact ⟨g,hg,rfl⟩
  intro y _ g hg
  rcases y with _|x
  · have hi : res K N M g ∈ localUpperRamificationGroup K N 0 := by
      rw [← upper_restrict K N M 0]
      exact ⟨g,hg,rfl⟩
    have hres := inertia_residue K N hi
    have hread := residue_action φ (γ (f (res K N M g))) (σ (res K N M g)) (by omega) (hφ _) hres
    refine iff_of_true (by simp [tests]) ?_
    intro U _ _ b
    exact fixed_constants (γ (f (res K N M g))) b
      ((toResidue (show 1 ≤ m by omega)).comp φ) hread
  have hr' : (algebraMap D M (r x))^2 = algebraMap C M (u x:C) := by
    rw [← map_pow,hr,← IsScalarTower.algebraMap_apply C D M]
  exact sign_over T K N C M hp h8 hn hB hu H ht hφ hv hg (fixed_above F C K M h0 hg)
    (hunit x) (ha x) hr'

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
