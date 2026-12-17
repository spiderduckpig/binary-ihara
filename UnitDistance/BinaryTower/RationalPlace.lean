module

public import UnitDistance.BinaryTower.GaloisSolution
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

/-! A concrete rational function field for the coordinate construction.
The power series live at s=0. The parameter is transcendental so the
extension can subsequently be considered at the pole of s. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates
open PowerSeries IntermediateField
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

variable (B : Type) [Field B] [CharP B 2]

abbrev Laurent := FractionRing (PowerSeries B)

def incl : PowerSeries B →ₐ[B] Laurent B :=
  IsScalarTower.toAlgHom B (PowerSeries B) (Laurent B)

def s : Laurent B := incl B X

def coeffs : PowerSeries k →+* Laurent B :=
  (incl B).toRingHom.comp (PowerSeries.map (ZMod.castHom (by decide : 2 ∣ 2) B))

theorem incl_inj : Function.Injective (incl B) :=
  IsFractionRing.injective (PowerSeries B) (Laurent B)

theorem coeffs_X : coeffs B X = s B := by
  rw [coeffs,RingHom.comp_apply,PowerSeries.map_X]
  rfl

theorem independent : Transcendental B (s B) := by
  apply transcendental_iff_injective.mpr
  intro p q he
  unfold s at he
  rw [Polynomial.aeval_algHom_apply,Polynomial.aeval_algHom_apply] at he
  apply Polynomial.coe_injective B
  apply incl_inj B
  have h (r : Polynomial B) :
      Polynomial.aeval (X : PowerSeries B) r = (r : PowerSeries B) := by
    rw [Polynomial.aeval_def]
    have hu : algebraMap B (PowerSeries B) = PowerSeries.C := by
      ext z
      simp [PowerSeries.algebraMap_apply]
    rw [hu,Polynomial.eval₂_C_X_eq_coe]
  rwa [← h,← h]

def rational : IntermediateField B (Laurent B) := IntermediateField.adjoin B {s B}

theorem parameter : coeffs B X ∈ (⊥ : IntermediateField (rational B) (Laurent B)) := by
  rw [coeffs_X]
  exact IntermediateField.mem_bot.mpr
    ⟨⟨s B,by apply IntermediateField.subset_adjoin; exact Set.mem_singleton _⟩,rfl⟩

variable [Fintype B] {R : Type} [Ring R] [CharP R 2] [Finite R]
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {L : ℕ}

theorem construct (hB : Fintype.card B = 64) (r : ℕ)
    (h₀ : W 0 = ⊤) (hl : W (L+1) = ⊥)
    (g : Weights W x) (hx : ∀ j, x (j+6*2^r) = x j) :
    let F := rational B
    let D := field F (coeffs B) x (6*2^r)
    let C := normalClosure F D (AlgebraicClosure F)
    Transcendental B (s B) ∧ FiniteDimensional F D ∧ Algebra.IsSeparable F D ∧
    Nonempty (D →ₐ[F] C) ∧ FiniteDimensional F C ∧ IsGalois F C ∧ IsPGroup 2 Gal(C/F) := by
  let F := rational B
  letI : CharP F 2 := charP_of_injective_ringHom (algebraMap B F).injective 2
  letI : CharP (Laurent B) 2 := charP_of_injective_ringHom (algebraMap B (Laurent B)).injective 2
  letI : CharP (AlgebraicClosure F) 2 :=
    charP_of_injective_ringHom (algebraMap F (AlgebraicClosure F)).injective 2
  exact ⟨independent B,galois (M:=AlgebraicClosure F) (coeffs B) r (algebraMap B F) hB
    (parameter B) h₀ hl g hx⟩

end
end UnitDistance.BinaryTower.Slope.Coordinates
