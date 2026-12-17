module

public import UnitDistance.BinaryTower.ExtendedSpace
public import UnitDistance.BinaryTower.FusionPolynomial

@[expose] public section

/-! Read a noncommutative binary series using the same finite basis as the Galois solutions. The parameter admits no analytic convergence assumptions. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates.Fuse
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open PowerSeries Finset
noncomputable section
variable {R : Type*} [Ring R] {I : Type*} [Fintype I] (b : Frame I R)

def read (s : PowerSeries R) (f : R →+ k) : PowerSeries k :=
  PowerSeries.mk (fun n => f (coeff n s))

theorem read_series (x : ℕ → R) (f : R →+ k) :
    read (series x).val f = scalar x f := by
  ext n
  rw [read,scalar,coeff_mk,coeff_mk,pc_coeff]

theorem read_mul (s t : PowerSeries R) (f : R →+ k) :
    read (s*t) f = ∑ i, read s (b.read i) * read t (left f (b.vec i)) := by
  ext n
  simp only [read,coeff_mk,coeff_mul,map_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro ij _
  conv => lhs; rw [← b.expand (coeff ij.1 s),sum_mul,map_sum]
  apply sum_congr rfl
  intro i _
  rcases binary (b.read i (coeff ij.1 s)) with h|h <;> simp [h,left]

theorem read_polynomial (s : PowerSeries R) {d : ℕ} (hd : ∀ i, d < i → coeff i s = 0)
    (f : R →+ k) :
    read s f = ∑ i ∈ range (d+1), if f (coeff i s) = 1 then X^i else 0 := by
  ext n
  rw [read,coeff_mk,map_sum,sum_eq_single n]
  · rcases binary (f (coeff n s)) with h|h <;> simp [h]
  · intro i _ hi
    split <;> simp [coeff_X_pow,Ne.symm hi]
  · intro hn
    rw [mem_range] at hn
    rw [hd n (by omega),map_zero,ite_eq_right (by decide),map_zero]

variable {K D M A : Type*} [Field K] [Field D] [Field M] [Ring A] [Algebra M A]
    (ι : R →+* A) (e : PowerSeries k →+* K) (i : D →+* K) (v : D →+* M)

def Represents (s : PowerSeries R) (p : (R →+ k) →+ D) : Prop :=
  ∀ f, i (p f) = e (read s f)

def image (p : (R →+ k) →+ D) : A :=
  b.pack (v.toAddMonoidHom.comp p) ι.toAddMonoidHom

theorem image_mul {s t : PowerSeries R} {p q r : (R →+ k) →+ D}
    (hp : Represents e i s p) (hq : Represents e i t q) (hr : Represents e i (s*t) r) :
    image b ι v r = image b ι v p * image b ι v q := by
  unfold Represents at hp hq hr
  have hv (f : R →+ k) : v (r f) = ∑ j, v (p (b.read j)) * v (q (left f (b.vec j))) := by
    simp only [← map_mul,← map_sum]
    apply congrArg v
    apply i.injective
    rw [hr,read_mul b,map_sum,map_sum]
    simp only [map_mul,hp,hq]
  unfold image
  conv => lhs; rw [Frame.pack]
  conv => rhs; lhs; rw [Frame.pack]
  have he (w : R) : ι.toAddMonoidHom w = ι w := rfl
  have he' (w : D) : v.toAddMonoidHom w = v w := rfl
  simp only [AddMonoidHom.comp_apply,he,he',hv,sum_smul]
  rw [sum_comm,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [smul_mul_assoc,← Frame.push_left,Frame.pack,smul_sum]
  apply sum_congr rfl
  intro l _
  exact mul_smul _ _ _

variable [CharP D 2]

def finiteReading (s : PowerSeries R) (d : ℕ) (a : D) : (R →+ k) →+ D :=
  ∑ j ∈ range (d+1), atom (coeff j s) (a^j)

theorem finite_rep (s : PowerSeries R) {d : ℕ} (hd : ∀ j, d < j → coeff j s = 0)
    {a : D} (ha : i a = e X) :
    Represents e i s (finiteReading s d a) := by
  intro f
  rw [read_polynomial s hd,finiteReading,AddMonoidHom.finsetSum_apply,map_sum,map_sum]
  apply sum_congr rfl
  intro j _
  rw [atom_apply]
  split <;> simp [ha]

end

end UnitDistance.BinaryTower.Slope.Coordinates.Fuse
