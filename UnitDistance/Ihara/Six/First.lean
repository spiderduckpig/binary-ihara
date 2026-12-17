module

public import UnitDistance.Ihara.Six.Marks
public import UnitDistance.Ihara.Six.Double
public import UnitDistance.Ihara.Six.Infinity

@[expose] public section

/-!
# The first quadratic step

The elliptic equation has its only pole at infinity, where the local
coefficient has to vanish to order two. Thus the Euler index changes
from −1 to 0. Every marked finite place splits into two branches.
-/
namespace UnitDistance.Ihara.Six
open Seed Series Curve LaurentSeries Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096

theorem field_of_ram {K : Type} [Field K] [CharP K 2] (v : Slot K)
    {f : K} {n : ℕ} (h : Nonempty (Ram (v.loc f) n)) (hn : 0 < n) :
    Nonempty (Quad f) := by
  obtain ⟨r⟩ := h
  apply Quad.exists_of_no_root
  intro a ha
  apply r.no_root hn (v.loc a)
  rw [← map_pow,← map_add,ha]

theorem infinity_ram : Nonempty (Ram (Point.infinity.loc (ell indet)) 2) := by
  rw [ell,map_add,map_pow,Point.infinity_x]
  exact Ram.elliptic _

def cubic : Quad (ell indet) :=
  Classical.choice (field_of_ram Point.infinity infinity_ram (by decide))

scoped instance cubicBase : Algebra k cubic.L := ZMod.algebra _ 2

def second : cubic.L := rhs (cubic.ι indet) cubic.y

namespace Marks
variable {S : Type} {f : S → ℕ} (a : Marks S f)

def finiteRoot (i : Base S) :
    {w : (a.atBase i).R⸨X⸩ // w^2+w = (a.atBase i).value (ell indet) ∧ Red w (a.first i)} :=
  Classical.indefiniteDescription _ (by
    have h := red_ell (a.atBase i).reduces
    rw [ell,← map_pow,← map_add] at h
    exact Family.solve h (a.equation i))

variable [Fintype S]

def models : a.line.Models (ell indet)
  | none => (Classical.choice infinity_ram).model (by decide)
  | some i => Family.split (a.finiteRoot i).val (a.finiteRoot i).property.1
      (a.finiteRoot i).property.2.bound

abbrev Place₁ := a.line.Above a.models

theorem smooth (i : Option (Base S)) (h : i ≠ none) : (a.models i).n = 0 := by
  cases i with
  | none => contradiction
  | some i => rfl

theorem first_index : 2 * (-1 : ℤ) + a.line.correction a.models none = 0 := by
  change 2 * (-1 : ℤ) + (finrank k (Fin 2 → k) : ℤ) = 0
  rw [finrank_pi,Fintype.card_fin]
  norm_num

def elliptic : Frame cubic.L a.Place₁ (cubic.ι a.support.t) 0 :=
  a.line.rise cubic a.models none a.smooth a.affine_first a.first_index

theorem affine_second : second ∈ affine (cubic.ι a.support.t) := by
  let A := normalization {cubic.ι a.support.t}
  let x := cubic.ι indet
  have hx : x ∈ A := (affine_map_iff (overF cubic.ι) a.support.t).mpr a.support.affine_indet
  have hy : cubic.y ∈ A := by
    apply Chart.as_integral
    rw [cubic.equation]
    exact (affine_map_iff (overF cubic.ι) a.support.t).mpr a.affine_first
  have hd : (den x)⁻¹ ∈ A := by
    have h : cubic.ι (den indet)⁻¹ ∈ A :=
      (affine_map_iff (overF cubic.ι) a.support.t).mpr a.affine_den
    rw [map_inv₀,den,map_add,map_add,map_pow,map_pow,map_one] at h
    exact h
  have ht : top x ∈ A :=
    A.add_mem (A.add_mem (A.add_mem (A.pow_mem hx 9) (A.pow_mem hx 6)) (A.pow_mem hx 5)) hx
  have hs : slope x ∈ A := A.add_mem (A.pow_mem hx 8) (A.pow_mem hx 4)
  rw [second,rhs,div_eq_mul_inv,← inv_pow]
  exact A.mul_mem (A.add_mem ht (A.mul_mem hs hy)) (A.pow_mem hd 2)

end Marks
end
end UnitDistance.Ihara.Six
