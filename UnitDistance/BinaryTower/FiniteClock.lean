module

public import UnitDistance.BinaryTower.ConstantsAction

@[expose] public section

/-! The period h of the unramified generator is exactly the degree
of the finite extension of constants. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates.Cross
open FiniteField
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section

variable {B₀ B M K₀ : Type*} [Field B₀] [Field B] [Fintype B₀] [Fintype B]
    [Algebra B₀ B] [Field M] [Field K₀] [Algebra K₀ M] {h : ℕ}
    {A : Type*} [Ring A]

theorem reduce (u : A) (hu : u^h = 1) (a : ℕ) : u^(a%h) = u^a := by
  conv => rhs; rw [← Nat.mod_add_div a h,pow_add,pow_mul,hu,one_pow,mul_one]

theorem synchronize (h₀ : Fintype.card B₀ = 64) (hB : Fintype.card B = 2^(6*h))
    {u : A} (hu : u^h = 1) {a b : ℕ}
    (he : frobeniusAlgHom B₀ B ^ a = frobeniusAlgHom B₀ B ^ b) : u^a = u^b := by
  have hf : orderOf (frobeniusAlgHom B₀ B) = h := by
    rw [orderOf_frobeniusAlgHom]
    apply Nat.pow_right_injective (show 1 < Fintype.card B₀ by omega)
    change Fintype.card B₀ ^ (Module.finrank B₀ B) = Fintype.card B₀ ^ h
    rw [← Module.card_eq_pow_finrank,hB,h₀,pow_mul,show (2:ℕ)^6 = 64 by decide]
  have ht : IsOfFinOrder (frobeniusAlgHom B₀ B) :=
    orderOf_pos_iff.mp (by rw [orderOf_frobeniusAlgHom]; exact Module.finrank_pos)
  have hm := ht.pow_inj_mod.mp he
  rw [hf] at hm
  rw [← reduce u hu a,hm,reduce u hu]

theorem ticks (j : B₀ →+* K₀) (h₀ : Fintype.card B₀ = 64)
    (i : B →+* M) (hB : Fintype.card B = 2^(6*h)) {u : A} (hu : u^h = 1) :
    ∃ n : Gal(M/K₀) → ℕ, Clock u n ∧
      (∀ σ : Gal(M/K₀), ∀ a : M, a^(2^(6*h)) = a → σ a = a^(2^(6*n σ))) ∧
      (∀ σ : Gal(M/K₀), (∀ a, σ (i a) = i a) → u^(n σ) = 1) ∧
      (∀ σ : Gal(M/K₀), (∀ a, σ (i a) = i (a^64)) → u^(n σ) = u) := by
  choose n hn using exponent j h₀ i hB
  let θ := frobeniusAlgHom B₀ B
  have he (σ : Gal(M/K₀)) (d : ℕ) (hd : ∀ a, σ (i a) = i ((θ^d) a)) :
      u^(n σ) = u^d := by
    apply synchronize h₀ hB hu
    exact AlgHom.ext (fun a => i.injective ((hn σ a).symm.trans (hd a)))
  have hf (σ : Gal(M/K₀)) (hs : ∀ a, σ (i a) = i a) : u^(n σ) = 1 := by
    rw [he σ 0 (fun a => by rw [hs,pow_zero]; rfl),pow_zero]
  refine ⟨n,⟨hf 1 (fun _ => rfl),?_⟩,fun σ => on_roots h₀ i hB (hn σ),hf,?_⟩
  · intro σ τ
    rw [← pow_add]
    apply he
    intro a
    rw [AlgEquiv.mul_apply,hn τ,hn σ,pow_add]
    rfl
  · intro σ hs
    rw [he σ 1,pow_one]
    intro a
    rw [hs,pow_one,show θ a = a ^ (Fintype.card B₀) from rfl,h₀]

end
end UnitDistance.BinaryTower.Slope.Coordinates.Cross
