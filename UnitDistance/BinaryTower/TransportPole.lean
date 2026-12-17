module

public import UnitDistance.BinaryTower.TransportTower

@[expose] public section

/-! The marked comparison above an eighth root. A single
equivariant map and a single translated pole read all unit signs
in every common Galois overfield. -/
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
open LocalFieldTheory.DiscreteValuationField.ValuedExtension
open IsLocalRing IsDiscreteValuationRing

variable {E B P : Type} [Field E] [Field B] [Fintype B] [Group P]
    (T : CompleteDVF.{0,0} E) {n : ℕ}
local notation "S" => T.valuationSubring

structure Pole (n : ℕ) (t : S) (c : B →+* S) (γ : P → S ≃+* S) (α : P → B) : Prop where
  data : ∃ (Y : E) (Γ : P → E ≃+* E),
    (t:E) * (Y^(2^n) + Y) = 1 ∧
    (∀ g y, Γ g (y:S) = (γ g y:E)) ∧
    (∀ g, γ g t = t) ∧
    ∀ g, Γ g Y = Y + (c (α g):E)

variable (K N C M : Type) [Field K] [Field N] [Field C] [Field M]
    [Algebra K N] [Algebra K M] [Algebra N M] [Algebra C M] [IsScalarTower K N M]
    [FiniteDimensional K N] [FiniteDimensional K M] [IsGalois K N] [IsGalois K M]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel C] [TopologicalSpace C] [IsNonarchimedeanLocalField C]

local notation "L" => localCompleteDVF K
local notation "A" => CompleteDVF.valuationSubring (localCompleteDVF C)
local notation "V" => chosenLocalExtensionCompleteDVF K N
local notation "R" => CompleteDVF.valuationSubring V
local notation "U" => chosenLocalExtensionCompleteDVF K M
local notation "W" => CompleteDVF.valuationSubring U
local notation "e₁" => ramificationIndex (CompleteDVF.toDVF L) (CompleteDVF.toDVF V)
local notation "m" => 4*e₁
local notation "hN" => chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension K N
local notation "hM" => chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension K M
local notation "σ" => valuationSubringAutOfUniqueExtension hN
local notation "τ" => valuationSubringAutOfUniqueExtension hM

variable [(chosenLocalExtensionCompleteDVF K N).valuation.HasExtension (chosenLocalExtensionCompleteDVF K M).valuation]
    [(localCompleteDVF C).valuation.HasExtension (chosenLocalExtensionCompleteDVF K M).valuation]
    [CharZero M] [CharP B 2] [CharP E 2]
local notation "ι" => algebraMap R W
local notation "j" => algebraMap A W
local notation "p" => algebraMap (CompleteDVF.valuationSubring L) R

theorem sign_over {π : (CompleteDVF.valuationSubring L)}
    (hp : Irreducible π) (h8 : π^8 = 2)
    (hn : 3 ≤ n) (hB : Fintype.card B = 2^n) (hu : Irreducible (2:A))
    {t : S} {c : B →+* S} {γ : P → S ≃+* S} {α : P → B}
    (H : Pole T n t c γ α)
    {f : Gal(N/K) →* P} {φ : S →+* CutRing R m} (ht : φ t = red m (p π))
    (hφ : ∀ g z, through m (σ g) (φ z) = φ (γ (f g) z))
    {v : B ≃+* ResidueField A} (hmatch : Matched ι j φ c v)
    {g : Gal(M/K)} (hg : g ∈ localUpperRamificationGroup K M 0)
    (hC : ∀ x, g (algebraMap C M x) = algebraMap C M x)
    {u a : A} (hunit : IsUnit u) (ha : u^86955 = 1 + 2*a)
    {r : M} (hr : r^2 = algebraMap C M (u:C)) :
    g r = r ↔ trace n (readDigit v a * α (f (res K N M g))^8) = 0 := by
  let : IsLocalHom ι := integer_local V U
  obtain ⟨Y,Γ,hY,hΓ,hfix,hα⟩ := H.data
  have he : 0 < e₁ := by
    have hd : 0 < Module.finrank K N := Module.finrank_pos
    rw [degree_formula L V] at hd
    exact Nat.pos_of_mul_pos_right hd
  have hpg : addVal R (p π) = e₁ :=
    addVal_integerMap_eq_ramificationIndex_of_irreducible L V hp
  have hv : ∀ z, τ g (ι z) = ι (σ (res K N M g) z) :=
    fun z => Subtype.ext (g.restrictNormal_commutes N (z:N)).symm
  have hi := inertia_residue K M hg
  have hs := residue_below ι (σ (res K N M g)) (τ g) hv hi
  have hy := all_jumps T hB φ c (Γ _) (γ (f (res K N M g))) (σ (res K N M g))
    (hΓ _) hY (hfix _) (hα _) (by omega) (hφ _) hs
  have hfixπ : τ g (ι (p π)) = ι (p π) := by
    rw [hv]
    exact congrArg ι (Subtype.ext ((res K N M g).commutes (π:K)))
  have hπ : residue W (ι (p π)) = 0 := by
    change ResidueField.map ι (residue R (p π)) = 0
    rw [show residue R (p π) = 0 from (residue_eq_zero_iff _).mpr (by
      rw [← pow_one (IsLocalRing.maximalIdeal R),mem_maximalIdeal_pow_iff_addVal_ge,hpg]
      exact_mod_cast he),map_zero]
  have hle : (chosenLocalExtensionCompleteDVF K M).valuation r ≤ 1 := by
    by_contra! hr'
    have hgt := one_lt_pow₀ hr' (by decide : (2:ℕ) ≠ 0)
    rw [← map_pow,hr] at hgt
    exact hgt.not_ge (show (chosenLocalExtensionCompleteDVF K M).valuation _ ≤ 1
      from (j u).property)
  let y : W := ⟨r,hle⟩
  have hr' : y^2 = j u := Subtype.ext hr
  have hne : (2:W) ≠ 0 := by
    intro hz
    have hh := congrArg (algebraMap W M) hz
    rw [map_ofNat,map_zero] at hh
    exact two_ne_zero hh
  have h8' : ι (p π)^8 = 2 := by
    rw [← map_pow,← map_pow,h8,map_ofNat,map_ofNat]
  have hj : ∀ a, τ g (j a) = j a := fun a => Subtype.ext (hC (a:C))
  have hh := unit_character ι j φ c (γ _) (σ _) (τ g) hn hB hu hpg (by omega) ht
    (hφ _) hy hmatch hv hi hj hne hπ hfixπ h8' hunit ha hr'
  rw [← hh]
  exact ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
