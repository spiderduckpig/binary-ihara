module

public import UnitDistance.BinaryTower.Generation
public import UnitDistance.BinaryTower.Ratio

@[expose] public section

/-! At a simple pole, the changes of solution generate the whole copy
of the binary algebra after scalar extension. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates
open PowerSeries Weights Finset IntermediateField
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

variable {M A : Type*} [Field M] [Ring A] [Algebra M A] {N : ℕ}

def combine (M : Type*) [Field M] [Algebra M A] (a : Fin N → A) :
    (Fin N → M) →ₗ[M] A where
  toFun v := ∑ i, v i • a i
  map_add' _ _ := by simp [add_smul,sum_add_distrib]
  map_smul' _ _ := by simp [smul_sum,mul_smul]

theorem recover {J : Type*} (a : Fin N → A) (S U : Submodule M A)
    (y : J → Fin N → M) (r : J → A)
    (hy : Submodule.span M (Set.range y) = ⊤) (hr : ∀ σ, r σ ∈ S)
    (h : ∀ σ, r σ - ∑ i, y σ i • a i ∈ U) :
    ∀ i, a i ∈ S ⊔ U := by
  have he : Submodule.span M (Set.range y) ≤ (S ⊔ U).comap (combine M a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ,rfl⟩
    apply Submodule.mem_sup.mpr
    refine ⟨r σ,hr σ,_,Submodule.neg_mem _ (h σ),?_⟩
    rw [← sub_eq_add_neg,sub_sub_cancel]
    rfl
  rw [hy] at he
  intro i
  have hu : combine M a (Pi.single i 1) ∈ S ⊔ U := he Submodule.mem_top
  rw [show combine M a (Pi.single i 1) = a i by
    simp [combine,Pi.single_apply,ite_smul]] at hu
  exact hu

variable {F K R I : Type*} [Field F] [Field K] [Algebra F K] [Ring R] [CharP R 2]
    [Fintype I] (b : Frame I R) (ι : R →+* A) (S : Subalgebra M A)
    (e : PowerSeries k →+* K) {W : ℕ → AddSubgroup R} {x : ℕ → R} {L : ℕ}
    {f : ℕ → R →+ k} (hN : 0 < N) (hx : ∀ j, x (j+N) = x j)
    (v : field F e x N →+* M)
    {O K' : Type*} [CommRing O] [IsDomain O] [IsIntegrallyClosed O]
    [Field K'] [Algebra O K'] [IsFractionRing O K'] [Algebra K' M] [Normal K' M] [CharP M 2]
    {B : Type*} [Field B] [Fintype B]

def conjugated (σ : Gal(M/K')) : field F e x N →+* M :=
  σ.toRingEquiv.toRingHom.comp v

theorem whole {t : O} {P : Ideal O} (hp : P.IsPrime) (ht : t ∈ P) (hu : t ∉ P^2)
    (g : Weights W x) (h₀ : W 0 = ⊤) (hl : W (L+1) = ⊥) (hg : Graded W x N)
    (h : Dual W x N f) (hX : e X ∈ (⊥ : IntermediateField F K))
    (hs : algebraMap K' M (algebraMap O K' t) * v (param F e x N hX) = 1)
    (i : B →+* M) (hB : Fintype.card B = 2^N)
    (r : Gal(M/K') → A) (hr : ∀ σ, r σ ∈ S)
    (he : ∀ σ, solution b ι e hN hx v 0 * r σ =
      solution b ι e hN hx (conjugated e v σ) 0) :
    ∀ z, ι z ∈ S := by
  apply generate ι S g h₀ hl hg
  refine recover (fun j : Fin N => ι (x j.val)) S.toSubmodule (extSpace M ι (W 2)) _ (fun σ => r σ - 1) (first_span e hp ht hu g h hN hx hX v hs i hB)
    (fun σ => S.sub_mem (hr σ) S.one_mem) ?_
  intro σ
  exact linear_ratio b ι e hN hx v (conjugated e v σ) g hl h (he σ)

end
end UnitDistance.BinaryTower.Slope.Coordinates
