module

public import UnitDistance.Ihara.High.FusionPolynomial
public import UnitDistance.BinaryTower.FusionCovariant

@[expose] public section

/-! The polynomial quotient has the same image under two embeddings that
agree on the parameter. It therefore cancels when multiplying the two
solution ratios. -/
namespace UnitDistance.Ihara.High.Fusion
open UnitDistance.BinaryTower.Slope (Weights series)
open UnitDistance.BinaryTower.Slope.Coordinates (Frame k)
open UnitDistance.BinaryTower.Slope.Coordinates.Fuse
  (Represents image image_mul finite_rep product_rep image_finite adjustment)
open PowerSeries
set_option autoImplicit false
noncomputable section

variable {R : Type*} [Ring R] {I : Type*} [Fintype I] (b : Frame I R)
variable {K D M A : Type*} [Field K] [Field D] [Field M] [Ring A] [Algebra M A]
    (ι : R →+* A) (e : PowerSeries k →+* K) (i : D →+* K) (v : D →+* M)

variable [CharP D 2]
variable [CharP R 2] {W : ℕ → AddSubgroup R} {x y : ℕ → R} {C : Cut} {L N : ℕ}
    (h : separate x y) (hx : Anchors C x L) (hy : Anchors C y L)
    (gx : Weights W x) (gy : Weights W y) (hn : W (L+1) = ⊥)
    (h₁ : ∀ j, x (j+N) = x j) (h₂ : ∀ j, y (j+N) = y j) (h0 : W 0 = ⊤)
    {a : D} (ha : i a = e X) {p q r : (R →+ k) →+ D}
    (hp : Represents e i (series x).val p)
    (hq : Represents e i (series y).val q)
    (hr : Represents e i (series (merge L N x y)).val r)

include h hx hy gx gy hn h₁ h₂ h0 ha hp hq hr in
theorem compare :
    image b ι v (adjustment L N x y a) * image b ι v r =
    image b ι v p * image b ι v q := by
  obtain ⟨u,hu⟩ := product_rep b e i hp hq
  rw [← image_mul b ι e i v hp hq hu]
  apply Eq.symm
  apply image_mul b ι e i v (s:=(gauge L N x y).val) _ hr
  · rw [gauge_eq]
    exact hu
  · exact finite_rep e i _ (fun _ hb => gauge_polynomial h hx hy gx gy hn h₁ h₂ h0 hb) ha

include h hx hy gx gy hn h₁ h₂ h0 ha hp hq hr in
theorem multiply {w : D →+* M} (hw : v a = w a)
    (hu : IsUnit (image b ι v p)) (ht : IsUnit (image b ι v q))
    {u t z : A} (hu' : image b ι v p * u = image b ι w p)
    (ht' : image b ι v q * t = image b ι w q)
    (hz : image b ι v r * z = image b ι w r)
    (hc : image b ι v q * u = u * image b ι v q) : z = u * t := by
  have hcmp (j : D →+* M) := compare b ι e i j h hx hy gx gy hn h₁ h₂ h0 ha hp hq hr
  have hf : image b ι v (adjustment L N x y a) = image b ι w (adjustment L N x y a) :=
    image_finite b ι v hw
  apply (IsUnit.isUnit_iff_mulLeft_bijective.mp (hu.mul ht)).1
  change (image b ι v p * image b ι v q) * z = (image b ι v p * image b ι v q) * (u*t)
  calc
    _ = image b ι w p * image b ι w q := by
      rw [← hcmp v,mul_assoc,hz,hf,hcmp w]
    _ = _ := by rw [← hu',← ht',mul_assoc,mul_assoc,← mul_assoc u _ t,← hc,mul_assoc]

end
end UnitDistance.Ihara.High.Fusion
