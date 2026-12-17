module

public import UnitDistance.Ihara.High.Limited
public import UnitDistance.BinaryTower.LastNumber
public import UnitDistance.BinaryTower.UpperAt

@[expose] public section

/-! # Taylor bounds and upper ramification

Apply the orbit estimates of the binary tower with the higher cut as
scale. The Frobenius exponent is allowed to depend on the residue
field of the extension.
-/

namespace UnitDistance.Ihara.High
open UnitDistance.BinaryTower UnitDistance.BinaryTower.Ramification.Local
open UnitDistance.MixedTower.Local
open RamificationTheory.HilbertRamification.Higher
open RamificationTheory.HilbertRamification
open ValuationTheory.DiscreteValuationField IsDiscreteValuationRing
open Slope Slope.Coordinates Slope.Hasse
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section

section
variable {B E : Type} [Field B] [Field E] [Algebra (Laurent B) E]
    {target : DVF.{0,0} E} [(laurentBase B).valuation.HasExtension target.valuation]
    [FiniteDimensional (Laurent B) E] [IsGalois (Laurent B) E]
    [Algebra.IsSeparable (laurentBase B).residueField target.residueField]
    (h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      (laurentBase B).toDVF target)

local instance : Fintype Gal(E/Laurent B) := Fintype.ofFinite _
local notation "G" => Gal(E/Laurent B)
local notation "I₀" => lowerRamificationGroup h 0
local notation "i₀" => intrinsicRamificationNumberOfUniqueExtension h

variable [CharP E 2] {Z : High.Cut}

theorem ramification_numbers (T : Expansion B E)
    (ht : ∀ y, ((localDepth target).scale Z.b).Bounded (Nat.card I₀ * (Z.a:ℤ)) (T.op y))
    {n : ℕ} (hn : 0 < n) (hf : ∀ a : target.residueField, a^(2^n) = a)
    (he : 1 < Nat.card I₀) (σ : G) (hσ : σ ≠ 1) :
    Z.b * ((∑ τ ∈ univ.erase (1 : G), (i₀ τ).toNat) + (i₀ σ).toNat) ≤
      Nat.card I₀ * Z.b + Nat.card I₀ * Z.a := by
  let d := (localDepth target).scale Z.b
  let u : ℤ := Nat.card I₀ * (Z.b:ℤ)
  let r : ℤ := Nat.card I₀ * (Z.a:ℤ)
  have hr : 0 ≤ r := by unfold r; positivity
  have d₁ := depths h
  have hu : 0 < u := mul_pos d₁.pos (by exact_mod_cast Z.den)
  have d₂ : BaseDepth B d u :=
    ⟨hu,d₁.time.scale Z.b,fun f => ((d₁.integral f).scale Z.b).weaken (by simp)⟩
  have hi (τ : G) : d.Over 0 (values h τ) := ((values_int h τ).scale Z.b).weaken (by simp)
  have hb (b : B) : b^(2^n) = b := by
    let v := (algebraMap (laurentBase B).residueField target.residueField).comp
      (residueEquiv B).symm.toRingHom
    apply v.injective
    rw [map_pow,hf]
  have hy : d.Over 1 (values h 1 ^ (2^n) - values h 1) :=
    ((frob_unit h hn hf he 1).scale Z.b).over.weaken (by
      rw [one_mul]; exact_mod_cast Z.den)
  have hs := orbit_first_at d₂ T (values h) 1 (orbit_integral h) n hn hb (hi _) hy
    ((frob_product h hn hf he).scale Z.b)
  have hh := Depth.orbit_bound 1 (orbit_control d₂ T (values h) 1 hr (orbit_integral h))
    (add_pos_of_pos_of_nonneg hu hr) hi (ht _) (T.start _) hs σ hσ
  have ha (τ : G) (hne : τ ≠ 1) :
      d.v (values h 1 - values h τ) = (Z.b:ℤ) * (i₀ τ).toNat :=
    congrArg ((Z.b:ℤ) * ·) (disp_number h hne).2
  have ht' : (∑ τ ∈ univ.erase (1 : G), d.v (values h 1 - values h τ)) =
      (Z.b:ℤ) * ∑ τ ∈ univ.erase (1 : G), ((i₀ τ).toNat:ℤ) := by
    rw [mul_sum]
    exact sum_congr rfl fun τ hτ => ha τ (mem_erase.mp hτ).1
  change (∑ τ ∈ univ.erase (1 : G), d.v (values h 1 - values h τ)) +
    d.v (values h 1 - values h σ) ≤ u+r at hh
  rw [ht',ha σ hσ,← mul_add] at hh
  unfold u r at hh
  exact_mod_cast hh

end

section
variable {K E : Type} [Field K] [Field E] [Algebra K E]
    {base : DVF.{0,0} K} {target : DVF.{0,0} E}
    [base.valuation.HasExtension target.valuation]
    [FiniteDimensional K E] [IsGalois K E]
    [Algebra.IsSeparable base.residueField target.residueField]
    (h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      base target)

local instance : Fintype Gal(E/K) := Fintype.ofFinite _
local notation "G" => Gal(E/K)
local notation "I₀" => lowerRamificationGroup h 0
local notation "i₀" => intrinsicRamificationNumberOfUniqueExtension h
local notation "U" => upperRamificationGroupOfUniqueExtension h

theorem upper_at {Z : High.Cut}
    (hl : 1 < Nat.card I₀ → ∀ σ : G, σ ≠ 1 →
      Z.b * ((∑ τ ∈ univ.erase (1:G), (i₀ τ).toNat) + (i₀ σ).toNat) ≤
        Nat.card I₀ * Z.b + Nat.card I₀ * Z.a)
    {t : ℝ} (ht : (Z.a:ℝ)/Z.b < t) : U t = ⊥ := by
  apply eq_bot_iff.mpr
  intro σ hσ
  rw [Subgroup.mem_bot]
  by_contra hs
  have ht₀ := (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans ht.le
  have hm : σ ∈ I₀ := lowerRamificationGroup_antitone h (psi_nonneg h ht₀) hσ
  letI : Nontrivial I₀ := ⟨⟨σ,hm⟩,1,fun he => hs (congrArg Subtype.val he)⟩
  have hp : 1 < Nat.card I₀ := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hw : (0:ℝ) < Nat.card I₀ := by exact_mod_cast Nat.card_pos (α:=I₀)
  have hb : (0:ℝ) < Z.b := by exact_mod_cast Z.den
  have hk := mul_le_mul_of_nonneg_left (upper_sum h ht₀ hs hσ) hb.le
  have hu : (Z.b:ℝ) * ((∑ τ ∈ univ.erase (1:G), ((i₀ τ).toNat:ℝ)) + (i₀ σ).toNat) ≤
      (Nat.card I₀:ℝ)*Z.b + (Nat.card I₀:ℝ)*Z.a := by exact_mod_cast hl hp σ hs
  have hh := mul_lt_mul_of_pos_left ((div_lt_iff₀ hb).mp ht) hw
  linarith [hk.trans hu]

end
end
end UnitDistance.Ihara.High
