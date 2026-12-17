module

public import UnitDistance.BinaryTower.LocalPlace
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

@[expose] public section

/-! Embed the scalar solution at infinity by sending the parameter
of the rational function field to the inverse uniformizer. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates.Place
open IntermediateField algebraAdjoinAdjoin
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section

variable (B : Type) [Field B] [CharP B 2]

def generator : rational B := AdjoinSimple.gen B (s B)

theorem reciprocal :
    ∃ q : rational B →+* Laurent B, q (generator B) = (s B)⁻¹ := by
  let E := Polynomial.algEquivOfTranscendental B (s B) (independent B)
  have hh : Transcendental B (s B)⁻¹ :=
    fun h => independent B (IsAlgebraic.inv_iff.mp h)
  let f := (Polynomial.aeval (R:=B) (s B)⁻¹).toRingHom.comp E.symm.toRingEquiv.toRingHom
  have hf : Function.Injective f :=
    (transcendental_iff_injective.mp hh).comp E.symm.injective
  let q : adjoin B {s B} →+* Laurent B := IsFractionRing.lift hf
  refine ⟨q,?_⟩
  change q (algebraMap (Algebra.adjoin B {s B}) (adjoin B {s B})
    ⟨s B,Algebra.self_mem_adjoin_singleton B (s B)⟩) = _
  rw [show (⟨s B,Algebra.self_mem_adjoin_singleton B (s B)⟩ : Algebra.adjoin B {s B}) =
    E Polynomial.X from (Polynomial.algEquivOfTranscendental_apply_X _ _ _).symm]
  rw [show q = IsFractionRing.lift hf from rfl,IsFractionRing.lift_algebraMap]
  change Polynomial.aeval (R:=B) (s B)⁻¹ (E.symm (E Polynomial.X)) = _
  rw [E.symm_apply_apply,Polynomial.aeval_X]

theorem s_nonzero : s B ≠ 0 := by
  intro h
  exact PowerSeries.X_ne_zero ((incl_inj B) (h.trans (map_zero (incl B)).symm))

variable {M : Type} [Field M] [IsAlgClosed M] [Algebra (Laurent B) M]
    {R : Type} [Ring R] [CharP R 2] [Finite R]
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {L N : ℕ}

theorem prolong {F D K U : Type} [Field F] [Field D] [Algebra F D]
    [FiniteDimensional F D] [Field K] [Field U] [IsAlgClosed U] [Algebra K U]
    (j : F →+* K) :
    ∃ v : D →+* U, ∀ a, v (algebraMap F D a) = algebraMap K U (j a) := by
  letI : Algebra F U := ((algebraMap K U).comp j).toAlgebra
  let v : D →ₐ[F] U := IsAlgClosed.lift (R:=F)
  exact ⟨v.toRingHom,v.commutes⟩

theorem embed (g : Weights W x) (h₀ : W 0 = ⊤) (hl : W (L+1) = ⊥)
    (hN : 0 < N) (hx : ∀ i, x (i+N) = x i) :
    ∃ v : field (rational B) (coeffs B) x N →+* M,
      algebraMap (Laurent B) M (s B) *
        v (param (rational B) (coeffs B) x N (Coordinates.parameter B)) = 1 := by
  let F := rational B
  let D := field F (coeffs B) x N
  letI : CharP F 2 := charP_of_injective_ringHom (algebraMap B F).injective 2
  letI : CharP (Laurent B) 2 := charP_of_injective_ringHom (algebraMap B (Laurent B)).injective 2
  have hs : coeffs B PowerSeries.X ∈ separableClosure F (Laurent B) :=
    (show (⊥ : IntermediateField F (Laurent B)) ≤ _ from bot_le) (Coordinates.parameter B)
  letI : FiniteDimensional F D := finite_field (coeffs B) hs h₀ hl hN g hx
  obtain ⟨q,hq⟩ := reciprocal B
  obtain ⟨v,hv⟩ := prolong (D:=D) (U:=M) q
  have he : param F (coeffs B) x N (Coordinates.parameter B) =
      algebraMap F D (generator B) := by
    apply Subtype.ext
    exact coeffs_X B
  refine ⟨v,?_⟩
  rw [he,hv,hq,← map_mul,mul_inv_cancel₀ (s_nonzero B),map_one]

end
end UnitDistance.BinaryTower.Slope.Coordinates.Place
