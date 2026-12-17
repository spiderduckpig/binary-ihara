module

public import UnitDistance.Ihara.High.JetSpecialize
public import UnitDistance.BinaryTower.CoordinateDepth
public import Mathlib.Data.Nat.Periodic

@[expose] public section

/-! The pole estimate bounds the Taylor expansion of each coordinate
by a line of slope `e * A.a`. The intercept absorbs the least depth of
all shifts and functionals as well as the pole slack. -/
namespace UnitDistance.Ihara.High
open UnitDistance.BinaryTower.Slope (Depth Weights)
open UnitDistance.BinaryTower.Slope.Coordinates
open UnitDistance.BinaryTower.Slope.Coordinates.Place
open UnitDistance.BinaryTower.Slope.Depth (over_sum)
open UnitDistance.BinaryTower.Slope.Hasse (BaseDepth Expansion)
open PowerSeries Finset
set_option autoImplicit false
set_option maxHeartbeats 420000
noncomputable section

variable {B E : Type} [Field B] [Field E] [Algebra (Laurent B) E]
    [CharP B 2] [CharP E 2] {A : Cut} {D : Depth E} {e : ℤ} (d : BaseDepth B D (e*A.b))
    (T : Expansion B E) {R : Type} [Ring R] [CharP R 2] [Finite R]
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {L N : ℕ}

theorem scale_width (he : 0 ≤ e) {a b : ℕ} (hb : b ∈ range (width A L a + 1)) (m : ℤ) :
    m - e*slack A (L+2) L L - e*A.a*a ≤ (b:ℤ)*(-(e*A.b))+m := by
  have he' : (A.b:ℤ)*b ≤ A.a*(a:ℤ) + ↑(slack A (L+2) L L) := by exact_mod_cast width_le hb
  nlinarith [mul_le_mul_of_nonneg_left he' he]

include d in
theorem uniform_coordinate_depth (he : 0 ≤ e) (hN : 0 < N) (hx : ∀ i, x (i+N) = x i)
    (h₀ : W 0 = ⊤) (hn : W (L+1) = ⊥) (g : Weights W x) (h : Anchors A x L)
    (w : ground B x N →+* E) (ht : algebraMap (Laurent B) E (s B) * w (pole B x N) = 1) :
    ∃ m : ℤ, ∀ j (f : R →+ k), D.Lower (e*A.a) m (T.op (point (coeffs B) hN hx w j f)) := by
  classical
  have hp : D.At (-(e*A.b)) (w (pole B x N)) := by
    rw [← inv_eq_of_mul_eq_one_right ht]
    exact d.time.inv
  let ψ := point (coeffs B) hN hx w
  have hψ : Function.Periodic ψ N := point_period (coeffs B) hN hx w
  letI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  letI : Finite (R →+ k) := Finite.of_injective (fun l : R →+ k => (l : R → k))
    (fun a b h => DFunLike.ext' h)
  letI := Fintype.ofFinite (R →+ k)
  obtain ⟨u, _, hu⟩ := exists_min_image univ
    (fun p : Fin N × (R →+ k) => D.v (ψ p.1 p.2)) univ_nonempty
  have hl (j : ℕ) (q : R →+ k) : D.Over (D.v (ψ u.1 u.2)) (ψ j q) := by
    apply (D.cover _).weaken
    rw [← hψ.map_mod_nat j]
    exact hu (⟨j % N, Nat.mod_lt j hN⟩, q) (mem_univ _)
  refine ⟨D.v (ψ u.1 u.2) - e*slack A (L+2) L L, ?_⟩
  intro j f a
  rw [coefficient (coeffs B) hN hx (UnitDistance.BinaryTower.Slope.Coordinates.parameter B) w T h₀ hn g h ht]
  apply over_sum
  intro b hb
  exact ((hp.over.pow b).mul (hl j _)).weaken (scale_width he hb _)

include d in
theorem coordinate_depth (he : 0 ≤ e) (hN : 0 < N) (hx : ∀ i, x (i+N) = x i)
    (h₀ : W 0 = ⊤) (hn : W (L+1) = ⊥) (g : Weights W x) (h : Anchors A x L)
    (w : ground B x N →+* E) (ht : algebraMap (Laurent B) E (s B) * w (pole B x N) = 1)
    (j : ℕ) (f : R →+ k) : D.Bounded (e*A.a) (T.op (point (coeffs B) hN hx w j f)) := by
  obtain ⟨m, hm⟩ := uniform_coordinate_depth d T he hN hx h₀ hn g h w ht
  exact ⟨m, hm j f⟩

end
end UnitDistance.Ihara.High
