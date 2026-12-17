module

public import UnitDistance.BinaryTower.TransportClock
public import UnitDistance.BinaryTower.TransportSquare

@[expose] public section

/-! Correct an arbitrary lift with trivial clock by a square.
Every translation and every quadratic sign is unchanged by this
correction. The simple pole over the Laurent field of all chosen
constants supplies all translations before correction. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section


open UnitDistance.MixedTower.Local
open LocalFieldTheory RamificationTheory RamificationTheory.LocalField
open RamificationTheory.HilbertRamification.Higher
open RamificationTheory.DiscreteValuationField
open scoped ValuativeRel
open Finset
open ValuationTheory.DiscreteValuationField

open Slope Slope.Coordinates Slope.Coordinates.Place
attribute [local instance] Slope.Coordinates.Place.inclusion

variable (k : Type) [Field k] [Fintype k]
    {E B U : Type} [Field E] [Field B] [Field U] [Fintype B] [Fintype U]
    [Algebra (Laurent k) E] [FiniteDimensional (Laurent k) E] [IsGalois (Laurent k) E]
    (T : CompleteDVF.{0,0} E) (c : B →+* T.valuationSubring) (j : U →+* E)
local notation "P" => Gal(E/Laurent k)
local notation "H₀" => H k T c

theorem pole_translation [Algebra k U] [CharP E 2]
    (i : Laurent U →ₐ[Laurent k] E) {Y : E} {n : ℕ} (hn : 0 < n)
    (hB : Fintype.card B = 2^n)
    (hY : algebraMap (Laurent k) E (s k) * (Y^(2^n)+Y) = 1)
    {r : ℕ} (hU : Fintype.card U = (Fintype.card B)^r) (b : B) :
    ∃ g ∈ clockKernel k T c (i.toRingHom.comp (const U)), (g:P) Y = Y + (c b:E) := by
  let : Algebra (Laurent U) E := i.toRingHom.toAlgebra
  let : IsScalarTower (Laurent k) (Laurent U) E :=
    IsScalarTower.of_algebraMap_eq (fun a => (i.commutes a).symm)
  let : IsGalois (Laurent U) E := IsGalois.tower_top_of_isGalois (Laurent k) (Laurent U) E
  have he : algebraMap (Laurent U) E (algebraMap (PowerSeries U) (Laurent U) PowerSeries.X)
      * (Y-Y^(2^n)) = 1 := by
    change algebraMap (Laurent U) E (s U) * _ = _
    have hh : Y-Y^(2^n) = Y^(2^n)+Y := by linear_combination -twice (Y^(2^n))
    rw [← Place.parameter k U,← IsScalarTower.algebraMap_apply (Laurent k) (Laurent U) E,hh,hY]
  have hz (b : B) : (c b:E)^(2^n) = (c b:E) := by
    change (algebraMap T.valuationSubring E (c b))^_ = _
    rw [← map_pow,← map_pow,← hB,FiniteField.pow_card]
    rfl
  obtain ⟨g,hg⟩ := Slope.Pole.translations (Place.isPrime U) (inside U) (simple U) hn he (hz b)
  let a := g.restrictScalars (Laurent k)
  let l := i.toRingHom.comp (const U)
  have hf (x : U) : a (l x) = l x := g.commutes _
  have ha : a ∈ H₀ := by
    intro y
    have hh : (c y:E)^Fintype.card U = (c y:E) := by
      rw [hU,hB]
      clear hU
      induction r with
      | zero => rw [pow_zero,pow_one]
      | succ r ih => rw [pow_succ,pow_mul,ih,hz]
    obtain ⟨x,hx⟩ := field_range l hh
    rw [← hx,hf]
  exact ⟨⟨a,ha⟩,hf,hg⟩

theorem translation_square [CharP E 2] {Y : E} {α : P → B}
    (hα : ∀ g : P, g Y = Y + (c (α g):E)) (u v : H₀) :
    α ((u*v^2:H₀):P) = α (u:P) := by
  have hv : ((v:P)^2) Y = Y := by
    rw [sq,AlgEquiv.mul_apply,hα,map_add,hα,(mem_H k T c v).mp v.property,add_assoc,twice,add_zero]
  apply c.injective
  apply Subtype.ext
  apply add_left_cancel (a:=Y)
  rw [← hα,← hα]
  change (u:P) (((v:P)^2) Y) = _
  rw [hv]

theorem quadratic_square {C M : Type} [Field C] [Field M] [Algebra C M]
    {a : C} {x : M} (hx : x^2 = algebraMap C M a) (u v : Gal(M/C)) :
    (u*v^2) x = u x := by
  have hv : (v x)^2 = x^2 := by rw [← map_pow,hx,v.commutes]
  rw [sq,AlgEquiv.mul_apply,AlgEquiv.mul_apply]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv with h|h
  · rw [h,h]
  rw [h,map_neg,h,neg_neg]

variable (C M : Type) [Field C] [Field M] [Algebra C M]
    [ValuativeRel C] [TopologicalSpace C] [IsNonarchimedeanLocalField C]
    [FiniteDimensional C M] [IsGalois C M] [CharP E 2]

theorem correct_clock (p : Gal(M/C) →* H k T c) {Y : E} {α : P → B}
    (hα : ∀ g : P, g Y = Y + (c (α g):E))
    (hH : (H₀).index = 2) (hu : (Fintype.card k)^2 < Fintype.card U)
    (hp : IsPGroup 2 P) (hs : Function.Surjective p)
    (hi : ∀ x ∈ localUpperRamificationGroup C M 0, p x ∈ clockKernel k T c j)
    {x : Gal(M/C)} (hx : p x ∈ clockKernel k T c j) :
    ∃ y ∈ localUpperRamificationGroup C M 0,
      α (p x) = α (p y) ∧ ∀ (a : C) (z : M), z^2 = algebraMap C M a → x z = y z := by
  obtain ⟨g,hg⟩ := clock_proper k T c j hH hu
  obtain ⟨v,rfl⟩ := hs g
  obtain ⟨y,hy,w,rfl⟩ := inertia_square C M p (clockKernel k T c j) (hp.to_subgroup _) hi ⟨v,hg⟩ hx
  refine ⟨y,hy,?_,fun _ _ ha => quadratic_square ha y w⟩
  rw [map_mul,map_pow]
  exact translation_square k T c hα _ _

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
