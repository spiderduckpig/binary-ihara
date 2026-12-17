module

public import UnitDistance.BinaryTower.Monodromy

@[expose] public section

/-! A lift of Frobenius supplies the missing unramified generator.
Together with the translations this generates the crossed algebra. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates.Cross
open PowerSeries Weights IntermediateField
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

variable {R : Type*} [Ring R] {I : Type*} [Fintype I] {M A : Type*} [Field M]
    [Ring A] [Algebra M A] (b : Frame I R) (ι : R →+* A)
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {L N : ℕ} {f : ℕ → R →+ k}

theorem undo_left (S : Subalgebra M A) {a y : A} (ha : a-1 ∈ S)
    (hn : IsNilpotent (a-1)) (hy : a*y ∈ S) : y ∈ S := by
  obtain ⟨n,hn⟩ := hn
  have he : (a-1)^n * y = 0 := by rw [hn,zero_mul]
  clear hn
  induction n generalizing y with
  | zero =>
    rw [pow_zero,one_mul] at he
    rw [he]; exact S.zero_mem
  | succ n ih =>
    rw [pow_succ,mul_assoc] at he
    have hu := S.mul_mem ha hy
    rw [← mul_assoc,sub_mul,one_mul,show a*a-a=a*(a-1) by rw [mul_sub,mul_one],mul_assoc] at hu
    have hh := S.sub_mem hy (ih hu he)
    rwa [sub_mul,one_mul,sub_sub_cancel] at hh

theorem get_gen (g : Weights W x) (hl : W (L+1) = ⊥)
    (S : Subalgebra M A) (hs : ∀ z, ι z ∈ S) {a u : A}
    (ha : a-1 ∈ extSpace M ι (W 1)) (hu : a*u ∈ S) : u ∈ S := by
  have he : extSpace M ι (W 1) ≤ S.toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,_,rfl⟩
    exact hs z
  exact undo_left S (he ha) (ext_nil ι g hl ha) hu

variable [CharP M 2] [CharP R 2]
    {F K K₀ : Type*} [Field F] [Field K] [Algebra F K] [Field K₀] [Algebra K₀ M]
    (e : PowerSeries k →+* K) (hN : 0 < N) (hx : ∀ i, x (i+N) = x i)
    (v : field F e x N →+* M)
    {O K' : Type*} [CommRing O] [IsDomain O] [IsIntegrallyClosed O]
    [Field K'] [Algebra O K'] [IsFractionRing O K'] [Algebra K' M] [Normal K' M]
    {B : Type*} [Field B] [Fintype B] {u : A} {n : Gal(M/K₀) → ℕ}
    (D : Actions ι u n N)

include D b hN hx in
theorem crossed {t : O} {P : Ideal O} (hp : P.IsPrime) (ht : t ∈ P) (hu : t ∉ P^2)
    (g : Weights W x) (h₀ : W 0 = ⊤) (hl : W (L+1) = ⊥) (hg : Graded W x N)
    (h : Dual W x N f) (hX : e X ∈ (⊥ : IntermediateField F K))
    (hs : algebraMap K' M (algebraMap O K' t) * v (param F e x N hX) = 1)
    (i : B →+* M) (hB : Fintype.card B = 2^N)
    (hs' : ∀ σ : Gal(M/K₀), σ (v (param F e x N hX)) = v (param F e x N hX))
    (τ : R →+* R) (hτ : ∀ j, x (j+6) = τ (x j)) (hm : ∀ r, u * ι (τ r) = ι r * u)
    (hc : Clock u n)
    (hr : ∀ σ : Gal(M/K'), ∃ γ : Gal(M/K₀), u^(n γ) = 1 ∧ ∀ z, γ z = σ z)
    (hf : ∃ γ, u^(n γ) = u) :
    ∃ π : Gal(M/K₀) →* A, (∀ S : Subalgebra M A, (∀ σ, π σ ∈ S) →
      (∀ z, ι z ∈ S) ∧ u ∈ S) ∧
      ∀ σ, ∃ n : ℕ, ∃ a, π σ = a * u^n ∧ a - 1 ∈ extSpace M ι (W 1) := by
  obtain ⟨π,a,hπ,he,ha⟩ := produce b ι e hN hx v D g h₀ hl hX hs' τ hτ hm hc
  refine ⟨π,fun S hS => ?_,fun σ => ⟨n σ,a σ,hπ σ,ha σ⟩⟩
  choose γ hγ hv using hr
  have hι : ∀ z, ι z ∈ S := by
    refine whole b ι S e hN hx v hp ht hu g h₀ hl hg h hX hs i hB (fun σ => a (γ σ)) ?_ ?_
    · intro σ
      have hh := hS (γ σ)
      rwa [hπ,hγ,mul_one] at hh
    · intro σ
      have hd : conjugated e v (γ σ) = conjugated e v σ :=
        RingHom.ext (fun z => hv σ (v z))
      rw [he,hd]
  obtain ⟨σ,hσ⟩ := hf
  have hh := hS σ
  rw [hπ,hσ] at hh
  exact ⟨hι,get_gen ι g hl S hι (ha σ) hh⟩

end
end UnitDistance.BinaryTower.Slope.Coordinates.Cross
