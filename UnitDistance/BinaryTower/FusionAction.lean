module

public import UnitDistance.BinaryTower.FusionReading

@[expose] public section

/-! Two solution ratios multiply exactly after applying the merged alphabet. The finite polynomial correction cancels because the parameter is fixed. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates.Fuse
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open PowerSeries Finset
noncomputable section
variable {R : Type*} [Ring R] {I : Type*} [Fintype I] (b : Frame I R)

open Fusion

variable {K D M A : Type*} [Field K] [Field D] [Field M] [Ring A] [Algebra M A]
    (ι : R →+* A) (e : PowerSeries k →+* K) (i : D →+* K) (v : D →+* M)

include b in
theorem product_rep {s t : PowerSeries R} {p q : (R →+ k) →+ D}
    (hp : Represents e i s p) (hq : Represents e i t q) :
    ∃ r, Represents e i (s*t) r := by
  unfold Represents at hp hq
  let r (f : R →+ k) := ∑ j, p (b.read j) * q (left f (b.vec j))
  have hr (f : R →+ k) : i (r f) = e (read (s*t) f) := by
    simp only [r,read_mul b,map_sum,map_mul,hp,hq]
  have hz : r 0 = 0 := by
    apply i.injective
    rw [hr,show read (s*t) 0 = 0 by ext; simp [read],map_zero,map_zero]
  have ha (f g : R →+ k) : r (f+g) = r f + r g := by
    apply i.injective
    rw [map_add,hr,hr,hr,show read (s*t) (f+g) = read (s*t) f + read (s*t) g by
      ext; simp [read],map_add]
  exact ⟨⟨⟨r,hz⟩,ha⟩,hr⟩

variable [CharP D 2]

theorem image_finite {d : ℕ} {s : PowerSeries R} {a : D} {w : D →+* M} (h : v a = w a) :
    image b ι v (finiteReading s d a) = image b ι w (finiteReading s d a) := by
  unfold image
  congr 1
  apply AddMonoidHom.ext
  intro f
  change v ((finiteReading s d a) f) = w ((finiteReading s d a) f)
  rw [finiteReading,AddMonoidHom.finsetSum_apply,map_sum,map_sum]
  apply sum_congr rfl
  intro j _
  rw [atom_apply]
  split <;> simp [h]

variable [CharP R 2] {W : ℕ → AddSubgroup R} {x y : ℕ → R} {C : Cut} {L N : ℕ}
    (h : separate x y) (hx : Anchors C x L) (hy : Anchors C y L)
    (gx : Weights W x) (gy : Weights W y) (hn : W (L+1) = ⊥)
    (h₁ : ∀ j, x (j+N) = x j) (h₂ : ∀ j, y (j+N) = y j) (h0 : W 0 = ⊤)
    {a : D} (ha : i a = e X) {p q r : (R →+ k) →+ D}
    (hp : Represents e i (series x).val p)
    (hq : Represents e i (series y).val q)
    (hr : Represents e i (series (merge L N x y)).val r)

def adjustment (L N : ℕ) (x y : ℕ → R) (a : D) :=
  finiteReading (gauge L N x y).val (extent L (L+1)) a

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

end UnitDistance.BinaryTower.Slope.Coordinates.Fuse
