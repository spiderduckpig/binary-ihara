module

public import UnitDistance.BinaryTower.Matrices

@[expose] public section

/-! Action of the Galois group on the finite constants in an overfield.
Use a single embedding, without identifying the different base fields
by instances of scalar towers. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates.Cross
open Polynomial FiniteField
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

variable {B₀ B M K₀ : Type*} [Field B₀] [Field B] [Fintype B₀] [Fintype B]
    [Algebra B₀ B] [Field M] [Field K₀] [Algebra K₀ M] {N : ℕ}

theorem all_roots (i : B →+* M) (hB : Fintype.card B = 2^N)
    {z : M} (hz : z^(2^N) = z) : ∃ a, i a = z := by
  let q := Fintype.card B
  let P : Polynomial B := X ^ q - X
  have hq : 1 < q := Fintype.one_lt_card
  have hs : P.Splits := by
    rw [splits_iff_card_roots]
    unfold P q
    rw [X_pow_card_sub_X_natDegree_eq B hq,roots_X_pow_card_sub_X]
    simp [q]
  have hp : P ≠ 0 := X_pow_card_sub_X_ne_zero B hq
  have hr : (P.map i).IsRoot z := by
    rw [IsRoot.def]
    simp [P,q,hB,hz]
  exact hs.mem_range_of_isRoot hp hr

theorem exponent (j : B₀ →+* K₀) (h₀ : Fintype.card B₀ = 64)
    (i : B →+* M) (hB : Fintype.card B = 2^N) (σ : Gal(M/K₀)) :
    ∃ d : ℕ, ∀ a, σ (i a) = i ((frobeniusAlgHom B₀ B ^ d) a) := by
  have h (a : B) : ∃ c, i c = σ (i a) := by
    apply all_roots i hB
    rw [← map_pow,← map_pow,← hB,pow_card]
  choose p hp using h
  let ψ : B →ₐ[B₀] B :=
    { toFun := p
      map_one' := i.injective (by rw [hp,map_one,map_one])
      map_zero' := i.injective (by rw [hp,map_zero,map_zero])
      map_add' a b := i.injective (by simp only [hp,map_add])
      map_mul' a b := i.injective (by simp only [hp,map_mul])
      commutes' a := by
        apply i.injective
        rw [hp]
        apply residue j h₀ σ
        rw [← map_pow,← map_pow,show 2^6 = Fintype.card B₀ from h₀.symm,pow_card] }
  obtain ⟨d,hd⟩ := (bijective_frobeniusAlgHom_pow B₀ B).2 ψ
  refine ⟨d.val,fun a => ?_⟩
  change frobeniusAlgHom B₀ B ^ d.val = ψ at hd
  rw [hd]
  exact (hp a).symm

theorem on_roots (h₀ : Fintype.card B₀ = 64) (i : B →+* M) (hB : Fintype.card B = 2^N)
    {σ : Gal(M/K₀)} {d : ℕ}
    (hd : ∀ a, σ (i a) = i ((frobeniusAlgHom B₀ B ^ d) a))
    (z : M) (hz : z^(2^N) = z) : σ z = z^(2^(6*d)) := by
  obtain ⟨a,rfl⟩ := all_roots i hB hz
  rw [hd,AlgHom.coe_pow,coe_frobeniusAlgHom,pow_iterate,map_pow,h₀,pow_mul,show (2:ℕ)^6 = 64 by decide]

end
end UnitDistance.BinaryTower.Slope.Coordinates.Cross
