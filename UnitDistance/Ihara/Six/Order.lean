module

public import UnitDistance.Ihara.Six.Quadratic
public import UnitDistance.Ihara.NormalizationMap

@[expose] public section

/-!
# The affine basis and the reciprocal norm test
-/

namespace UnitDistance.Ihara.Six.Quad
open Seed Curve
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {K : Type} [Field K] [CharP K 2] [Algebra k K] {f t : K}
  (u : Quad f) [Algebra k u.L]

theorem integral {s : Set K} (hf : f ∈ normalization s) (a b : K) :
    u.row (a,b) ∈ normalization ((overF u.ι) '' s) ↔
      a ∈ normalization s ∧ b ∈ normalization s := by
  let e := overF u.ι
  have hy : u.y^2 + u.y ∈ e.range := ⟨f,u.equation.symm⟩
  have hi : u.y ∈ normalization (e '' s) := by
    apply Chart.as_integral
    rw [u.equation]
    exact (normalization_image_iff e s).mpr hf
  have hs : ∀ x ∈ e '' s, x ∈ e.range := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩
  exact (Chart.step_integral e.range (f:=u.ι) rfl hs hy u.bij.1 hi (a,b)).trans
    (and_congr (normalization_image_iff e s) (normalization_image_iff e s))

theorem affine_iff (hf : f ∈ affine t) (a b : K) :
    u.row (a,b) ∈ affine (u.ι t) ↔ a ∈ affine t ∧ b ∈ affine t := by
  have h := u.integral (s:={t}) hf a b
  rwa [Set.image_singleton] at h

theorem overlap_iff (hf : f ∈ affine t) (a b : K) :
    u.row (a,b) ∈ overlap (u.ι t) ↔ a ∈ overlap t ∧ b ∈ overlap t := by
  have h := u.integral (s:={t,t⁻¹}) (affine_le t hf) a b
  rwa [Set.image_insert_eq,Set.image_singleton,map_inv₀] at h

theorem regular {a b : K} (hf : f ∈ affine t) (hz : u.row (a,b) ∈ overlap (u.ι t)) :
    a^2+a*b+b^2*f ∈ overlap t := by
  obtain ⟨ha,hb⟩ := (u.overlap_iff hf _ _).mp hz
  let A := normalization {t,t⁻¹}
  exact A.add_mem (A.add_mem (A.pow_mem ha 2) (A.mul_mem ha hb))
    (A.mul_mem (A.pow_mem hb 2) (affine_le t hf))

theorem reciprocal {a b : K} (hb : b ∈ other t) (hn : a^2+a*b+b^2*f ∈ other t) :
    u.row (a,b) ∈ other (u.ι t) := by
  apply Chart.trace_norm (y:=u.row (a,b)+u.ι b)
  · rw [← add_assoc,Code.twice,zero_add]
    exact (other_map_iff (overF u.ι) t).mpr hb
  · have he : u.row (a,b) * (u.row (a,b)+u.ι b) = u.ι (a^2+a*b+b^2*f) := by
      rw [pair,map_add,map_add,map_mul,map_mul,map_pow,map_pow,← u.equation]
      linear_combination (u.ι a*u.ι b) * Code.twice u.y
    rw [he]
    exact (other_map_iff (overF u.ι) t).mpr hn

def linear : K × K →ₗ[k] u.L :=
  AddMonoidHom.toZModLinearMap 2 {
    toFun := u.row
    map_zero' := by simp [row,Residue.step]
    map_add' := by
      rintro ⟨a,b⟩ ⟨c,d⟩
      simp only [row,Residue.step,Prod.fst_add,Prod.snd_add,map_add]
      ring }

def affineMap (hf : f ∈ affine t) : affine t × affine t →ₗ[k] affine (u.ι t) :=
  (u.linear.comp ((affine t).subtype.prodMap (affine t).subtype)).codRestrict _
    (fun z => (u.affine_iff hf _ _).mpr ⟨z.1.property,z.2.property⟩)

theorem affine_bij (hf : f ∈ affine t) : Function.Bijective (u.affineMap hf) := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ h
    have he : (a.val,b.val) = (c.val,d.val) := u.bij.1 (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  · rintro ⟨z,hz⟩
    obtain ⟨⟨a,b⟩,rfl⟩ := u.bij.2 z
    obtain ⟨ha,hb⟩ := (u.affine_iff hf a b).mp hz
    exact ⟨(⟨a,ha⟩,⟨b,hb⟩),rfl⟩

end
end UnitDistance.Ihara.Six.Quad
