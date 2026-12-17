module

public import UnitDistance.BinaryTower.TransportPullback

@[expose] public section

/-! Absolute comparison at the dyadic pair. A finite family of
units may be specified in advance. All of its square roots in
the given closure are read by the single translation coordinate
on the kernel of the action on the chosen clock field. -/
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


open UnitDistance.BinaryTower.Ramification.Local
open Slope Slope.Coordinates Slope.Coordinates.Place IsLocalRing
attribute [local instance] Slope.Coordinates.Place.inclusion

variable (k : Type) [Field k] [Fintype k] {E B U X : Type} [Field E]
    [Algebra (Laurent k) E] [FiniteDimensional (Laurent k) E] [IsGalois (Laurent k) E]
    [Field B] [Fintype B] [CharP B 2] [Field U] [Fintype U] [Algebra k U] [Finite X]
    (F C Ω : Type) [Field F] [Field C] [Field Ω] [Algebra F C] [Algebra F Ω] [Algebra C Ω]
    [IsScalarTower F C Ω] [IsAlgClosure C Ω]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel C] [TopologicalSpace C] [IsNonarchimedeanLocalField C]
    [FiniteDimensional F C] [IsGalois F C] [CharZero F]
    [Valuation.HasExtension (ValuativeRel.valuation F) (ValuativeRel.valuation C)]
local notation "A" => CompleteDVF.valuationSubring (localCompleteDVF C)
local notation "P" => Gal(E/Laurent k)

/-- The choice of embedding of the finite clock field has no effect. -/
theorem clock_eq (T : CompleteDVF.{0,0} E) (c : B →+* T.valuationSubring)
    (i j : U →+* E) : clockKernel k T c i = clockKernel k T c j := by
  have h (e f : U →+* E) : clockKernel k T c e ≤ clockKernel k T c f := by
    intro g hg y
    obtain ⟨x,hx⟩ := field_range e (show (f y)^(Fintype.card U) = f y by
      rw [← map_pow,FiniteField.pow_card])
    rw [← hx]
    exact hg x
  exact le_antisymm (h i j) (h j i)

theorem absolute {d : ℕ} (hd : 2 ≤ d) (hk : Fintype.card k = 2^d)
    (hB : Fintype.card B = (Fintype.card k)^2) (hdeg : Module.finrank F C = 2)
    {Z : Cut} (hz : (Z.a:ℝ)/Z.b < 2) (hc : Limited (E:=E) (laurentBase k) Z)
    (hF : Nat.card (localCompleteDVF F).residueField = Fintype.card k)
    (hC : Nat.card (ResidueField A) = Fintype.card B)
    (h2 : Irreducible (2:(localCompleteDVF F).valuationSubring))
    (c : B →+* E) {Y b : E} (hp : algebraMap (Laurent k) E (s k) * b = 1)
    (hY : Y^(Fintype.card B) + Y = b)
    (i : Laurent U →ₐ[Laurent k] E) {l : ℕ} (hl : 1 < l)
    (hU : Fintype.card U = (Fintype.card B)^l) (hP : IsPGroup 2 P)
    {u a : X → A} (hunit : ∀ x, IsUnit (u x)) (ha : ∀ x, u x ^86955 = 1 + 2*a x) :
    ∃ (T : CompleteDVF.{0,0} E) (α : P → B) (v : B ≃+* ResidueField A)
      (p : Gal(Ω/C) →* H k T (integral_constants T c)),
      (H k T (integral_constants T c)).index = 2 ∧ (∀ g : P, g Y = Y + c (α g)) ∧
      Readout k T (integral_constants T c) (i.toRingHom.comp (const U))
        F C Ω u a (2*d) α ((Z.a:ℝ)/Z.b) v p := by
  let : CharP E 2 := charP_of_injective_ringHom c.injective 2
  let : CharZero C := charZero_of_injective_algebraMap (algebraMap F C).injective
  let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed C
  choose y hy using fun x => IsAlgClosed.exists_pow_nat_eq (algebraMap C Ω (u x:C)) zero_lt_two
  let D := IntermediateField.adjoin C (Set.range y)
  let : FiniteDimensional C D :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  let : FiniteDimensional F D := FiniteDimensional.trans F C D
  let r : X → D := fun x => ⟨y x,IntermediateField.subset_adjoin C _ (Set.mem_range_self _)⟩
  have hr : ∀ x, r x^2 = algebraMap C D (u x:C) := fun x => Subtype.ext (hy x)
  obtain ⟨T,hT,h,ht⟩ := hc
  have hq : Fintype.card B = 2^(2*d) := by rw [hB,hk,← pow_mul,Nat.mul_comm d]
  rw [hq] at hY
  have he : algebraMap (Laurent k) E (s k) * (Y^(2^(2*d)) + Y) = 1 := by rw [hY,hp]
  obtain ⟨α,hα,hm⟩ := direct k T h F C D hd hk hB hdeg (by positivity) hz ht hF hC h2
    (integral_constants T c) he hunit ha hr
  have hH := index_H k T (integral_constants T c) hk hB
  have hu : (Fintype.card k)^2 < Fintype.card U := by
    rw [← hB,hU]
    simpa only [pow_one] using pow_lt_pow_right₀ (Fintype.one_lt_card : 1 < Fintype.card B) hl
  obtain ⟨v,p,hm'⟩ := absolute_marks k T (integral_constants T c) F C Ω i (by omega) hq
    he hα hH hu hU hP hr hm
  exact ⟨T,α,v,p,hH,hα,hm'⟩


end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
