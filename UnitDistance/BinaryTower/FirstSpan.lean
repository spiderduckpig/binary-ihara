module

public import UnitDistance.BinaryTower.Moore

@[expose] public section

/-! The differences of the first coordinates under the full local
Galois group have full linear span over the target field. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates
open PowerSeries Weights IntermediateField
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

variable {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K]
    (e : PowerSeries k →+* K) {R : Type*} [Ring R] [CharP R 2]
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {N : ℕ} {f : ℕ → R →+ k}
    {O K' M : Type*} [CommRing O] [IsDomain O] [IsIntegrallyClosed O]
    [Field K'] [Algebra O K'] [IsFractionRing O K']
    [Field M] [Algebra K' M] [Normal K' M] [CharP M 2]
    {B : Type*} [Field B] [Fintype B]

def diffs (y : Fin N → M) (σ : Gal(M/K')) : Fin N → M :=
  fun j => σ (y j) - y j

theorem first_span {t : O} {P : Ideal O} (hp : P.IsPrime) (ht : t ∈ P) (hu : t ∉ P^2)
    (g : Weights W x) (h : Dual W x N f) (hN : 0 < N)
    (hx : ∀ j, x (j+N) = x j) (hX : e X ∈ (⊥ : IntermediateField F K))
    (v : field F e x N →+* M)
    (hs : algebraMap K' M (algebraMap O K' t) * v (param F e x N hX) = 1)
    (i : B →+* M) (hB : Fintype.card B = 2^N) :
    Submodule.span M (Set.range
      (diffs (K':=K') (fun j : Fin N => v (coord F e hN hx (f j.val))))) = ⊤ := by
  apply top_unique
  rw [← Moore.span_full i hB]
  apply Submodule.span_mono
  rintro _ ⟨b,rfl⟩
  have hb : (i b)^(2^N) = i b := by
    rw [← map_pow,← hB,FiniteField.pow_card]
  obtain ⟨σ,hσ⟩ := translate e hp ht hu g h hN hx hX v hs hb
  refine ⟨σ,?_⟩
  funext j
  change σ (v (coord F e hN hx (f j.val))) - v (coord F e hN hx (f j.val)) =
    (i b)^(2^j.val)
  rw [hσ j.val j.isLt,add_sub_cancel_left]

end
end UnitDistance.BinaryTower.Slope.Coordinates
