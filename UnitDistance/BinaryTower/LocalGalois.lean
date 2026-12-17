module

public import UnitDistance.BinaryTower.RealizationAt

@[expose] public section

/-! Construction at the actual local field B((t)). Its finite Galois
2-extension contains the specified unramified constant extension and
the solution evaluated at the pole. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates.Place
open IntermediateField
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

variable (B C : Type) [Field B] [Field C] [Algebra B C] [Fintype B] [Fintype C]
attribute [local instance] inclusion

theorem extend_constants {M : Type} [Field M] [Algebra (Laurent B) M]
    (i : Laurent C →ₐ[Laurent B] M) (E : IntermediateField (Laurent B) M)
    (h : ∀ z, i (const C z) ∈ E) :
    Nonempty (Laurent C →ₐ[Laurent B] E) := by
  have he : (⊤ : IntermediateField (Laurent B) (Laurent C)) ≤ E.comap i := by
    rw [← constants_generate B C]
    apply adjoin_le_iff.mpr
    rintro _ ⟨c,rfl⟩
    exact h c
  exact ⟨i.codRestrict E.toSubalgebra (fun a => he (show a ∈ (⊤ : IntermediateField (Laurent B) (Laurent C)) from trivial))⟩

theorem closed_lift {F D M : Type} [Field F] [Field D] [Field M] [Algebra F D]
    [Algebra F M] [IsAlgClosed M] [FiniteDimensional F D] : Nonempty (D →ₐ[F] M) :=
  ⟨IsAlgClosed.lift (R:=F)⟩

variable [CharP B 2] {R : Type} [Ring R] [CharP R 2] [Finite R]
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {L : ℕ}

abbrev ground (B : Type) [Field B] [CharP B 2] (x : ℕ → R) (N : ℕ) :=
  field (rational B) (coeffs B) x N

def pole (B : Type) [Field B] [CharP B 2] (x : ℕ → R) (N : ℕ) : ground B x N :=
  param (rational B) (coeffs B) x N (Coordinates.parameter B)

theorem local_field (r : ℕ) (hB : Fintype.card B = 64) (hC : Fintype.card C = 2^(6*2^r))
    (h₀ : W 0 = ⊤) (hl : W (L+1) = ⊥) (g : Weights W x)
    (hx : ∀ d, x (d+6*2^r) = x d) :
    let K := Laurent B
    let N := 6*2^r
    ∃ E : IntermediateField K (AlgebraicClosure K),
      FiniteDimensional K E ∧ IsGalois K E ∧ IsPGroup 2 Gal(E/K) ∧
      Nonempty (Laurent C →ₐ[K] E) ∧ Generated K E (pole B x N) (s B) N ∧
      ∃ w : ground B x N →+* E, algebraMap K E (s B) * w (pole B x N) = 1 := by
  intro K N
  let M := AlgebraicClosure K
  let F := rational B
  letI : CharP F 2 := charP_of_injective_ringHom (algebraMap B F).injective 2
  letI : CharP K 2 := charP_of_injective_ringHom (algebraMap B K).injective 2
  letI : CharP M 2 := charP_of_injective_ringHom (algebraMap K M).injective 2
  letI : FiniteDimensional K (Laurent C) := finite B C
  obtain ⟨i⟩ := closed_lift (F:=K) (M:=M) (D:=Laurent C)
  obtain ⟨q,hq⟩ := reciprocal B
  have he : algebraMap F (ground B x N) (generator B) = pole B x N := by
    apply Subtype.ext
    exact (coeffs_X B).symm
  have ht : s B * q (generator B) = 1 := by
    rw [hq,mul_inv_cancel₀ (s_nonzero B)]
  obtain ⟨E,hf,ha,hp,hs,hg,hw⟩ := realization_at K (i.toRingHom.comp (const C)) (const B)
    (coeffs B) q r hB hC (Coordinates.parameter B) h₀ hl g hx (pole B x N) (s B) ⟨_,he,ht⟩
  exact ⟨E,hf,ha,hp,extend_constants B C i E hs,hg,hw⟩

end
end UnitDistance.BinaryTower.Slope.Coordinates.Place
