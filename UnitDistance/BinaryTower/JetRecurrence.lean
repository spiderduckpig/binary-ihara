module

public import UnitDistance.BinaryTower.JetTerms
public import UnitDistance.BinaryTower.PoleTaylor

@[expose] public section

/-! The polynomial difference equation remains valid for the Taylor
series with coefficients in the finite coordinate field. -/
namespace UnitDistance.BinaryTower.Slope.Hasse
open PowerSeries Finset Coordinates Weights
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

variable {R : Type*} [Ring R] [CharP R 2] {x : ℕ → R} {W : ℕ → AddSubgroup R}
    {A : Cut} {L N : ℕ} {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K]
    (e : PowerSeries k →+* K) (hN : 0 < N) (hx : ∀ i, x (i+N) = x i)
    (hX : e X ∈ (⊥ : IntermediateField F K))

theorem jet_start (g : Weights W x) (hn : W (L+1) = ⊥) (h : Anchors A x L)
    (j : ℕ) (f : R →+ k) :
    constantCoeff (jet F e hN hx hX A L j f) = readAt F e hN hx j f := by
  apply (field F e x N).val.toRingHom.injective
  rw [← initial,jet_map e hN hx hX g hn h,initial,start (by simp)]
  rfl

theorem jet_rec (h₀ : W 0 = ⊤) (hn : W (L+1) = ⊥) (g : Weights W x) (h : Anchors A x L)
    (j : ℕ) (f : R →+ k) :
    jet F e hN hx hX A L j f = ∑ i ∈ range (stage L (L+1)+1),
      (PowerSeries.C (param F e x N hX) * (1+X))^i *
      jet F e hN hx hX A L (j+1) (left f (coeff i (transition (shiftLetters x j)).val)) ^ 2 := by
  let y := shiftLetters x j
  have he : advance y = shiftLetters x (j+1) := by
    funext i; simp only [y,advance,shiftLetters]; congr 1; omega
  let ι := (field F e x N).val.toRingHom
  have hi : Function.Injective (PowerSeries.map ι) := by
    intro p q hp
    apply PowerSeries.ext
    intro a
    apply ι.injective
    rw [← coeff_map,← coeff_map,hp]
  apply hi
  rw [jet_map e hN hx hX g hn h,finite_sum y f (fun i hi => (g.shifted j).polynomial h₀ hn hi),
    map_sum,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [part,he,map_mul,map_pow,map_pow,parameter]
  simp only [map_mul,map_pow,map_C,map_add,map_one,map_X,ι,jet_map e hN hx hX g hn h]
  rfl

end
end UnitDistance.BinaryTower.Slope.Hasse
