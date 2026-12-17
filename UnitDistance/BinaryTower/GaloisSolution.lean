module

public import UnitDistance.BinaryTower.PeriodConstants
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

/-!
# Finite Galois 2-extension from a periodic solution

Work over a field containing the 64-element residue field, with the
formal parameter in that base field. Form the normal closure in an
algebraic closure. The field of the original coordinates need not
be assumed normal.
-/
namespace UnitDistance.BinaryTower.Slope.Coordinates
open IntermediateField Polynomial
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

variable {F M : Type*} [Field F] [Field M] [Algebra F M]
    {B : Type*} [Field B] [Fintype B]

theorem residue (i : B →+* F) (hB : Fintype.card B = 64) (σ : M ≃ₐ[F] M) :
    fixesRoots σ 6 := by
  let q := Fintype.card B
  let P : Polynomial B := X ^ q - X
  have hq : 1 < q := Fintype.one_lt_card
  have hs : P.Splits := by
    rw [splits_iff_card_roots]
    unfold P q
    rw [FiniteField.X_pow_card_sub_X_natDegree_eq B hq,FiniteField.roots_X_pow_card_sub_X]
    simp [q]
  have hp : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero B hq
  intro z hz
  let u := (algebraMap F M).comp i
  have hr : (P.map u).IsRoot z := by
    rw [IsRoot.def]
    change z ^ 64 = z at hz
    simp [P,q,hB,hz]
  obtain ⟨y,rfl⟩ := hs.mem_range_of_isRoot hp hr
  exact σ.commutes (i y)

theorem normal_separable {D : Type*} [Field D] [Algebra F D] [Algebra.IsSeparable F D] :
    Algebra.IsSeparable F (normalClosure F D M) := by
  apply (le_separableClosure_iff F M _).mp
  apply normalClosure_le_iff.mpr
  intro f a ha
  obtain ⟨x,rfl⟩ := ha
  apply mem_separableClosure_iff.mpr
  change IsSeparable F (f x)
  rw [IsSeparable,minpoly.algHom_eq f f.injective]
  exact Algebra.IsSeparable.isSeparable F x

variable [CharP F 2] [CharP M 2] [Normal F M] [IsAlgClosed M] {K : Type*} [Field K] [Algebra F K]
    [CharP K 2] (e : PowerSeries k →+* K)
    {R : Type*} [Ring R] [CharP R 2] [Finite R]
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {L : ℕ}

theorem galois (r : ℕ) (i : B →+* F) (hB : Fintype.card B = 64)
    (hX : e PowerSeries.X ∈ (⊥ : IntermediateField F K)) (h₀ : W 0 = ⊤)
    (hl : W (L+1) = ⊥) (g : Weights W x) (hx : ∀ j, x (j+6*2^r) = x j) :
    let D := field F e x (6*2^r)
    let C := normalClosure F D M
    FiniteDimensional F D ∧ Algebra.IsSeparable F D ∧
    Nonempty (D →ₐ[F] C) ∧ FiniteDimensional F C ∧ IsGalois F C ∧ IsPGroup 2 Gal(C/F) := by
  intro D C
  have hx' : e PowerSeries.X ∈ separableClosure F K :=
    (show (⊥ : IntermediateField F K) ≤ separableClosure F K from bot_le) hX
  have hn : 0 < 6*2^r := by positivity
  letI : FiniteDimensional F D := finite_field e hx' h₀ hl hn g hx
  letI : Algebra.IsSeparable F D := field_separable e hx' h₀ hl hn g hx
  letI : Algebra.IsSeparable F C := normal_separable
  let v : D →ₐ[F] M := IsAlgClosed.lift (R:=F)
  exact ⟨inferInstance,inferInstance,⟨v.codRestrict C.toSubalgebra (fun a =>
    v.fieldRange_le_normalClosure ⟨a,rfl⟩)⟩,inferInstance,⟨⟩,
    power_group e r hX h₀ hl g hx (residue i hB)⟩

end
end UnitDistance.BinaryTower.Slope.Coordinates
