module

public import Ihara.PrimeIndex
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

/-!
# Fibres of the map between coset spaces

When K is the kernel of a quadratic character on H, the fibre over gH
consists of gK and ghK for any h on which the character is nonzero.
No normality in the ambient group is needed.
-/

namespace Ihara.Cosets
noncomputable section
set_option autoImplicit false

variable {G : Type} [Group G] {H J : Subgroup G} (h : J ≤ H)

def project : G ⧸ J → G ⧸ H :=
  Quotient.map' id (fun _ _ he =>
    QuotientGroup.leftRel_apply.mpr (h (QuotientGroup.leftRel_apply.mp he)))

theorem project_mk (g : G) :
    project h (QuotientGroup.mk g) = QuotientGroup.mk g := rfl

theorem project_smul (g : G) (q : G ⧸ J) :
    project h (g • q) = g • project h q :=
  QuotientGroup.induction_on q fun _ => rfl

theorem project_right (g : G) (a : H) :
    project h (QuotientGroup.mk (g * a.val)) = QuotientGroup.mk g := by
  rw [project_mk,eq_comm,QuotientGroup.eq,inv_mul_cancel_left]
  exact a.property

variable (χ : H →* Multiplicative (ZMod 2)) (a : H)

theorem two (ha : χ a = Multiplicative.ofAdd 1)
    (g : G) (q : G ⧸ nextSubgroup H χ)
    (hq : project (next_le H χ) q = QuotientGroup.mk g) :
    q = QuotientGroup.mk g ∨ q = QuotientGroup.mk (g * a.val) := by
  obtain ⟨s,rfl⟩ := QuotientGroup.mk_surjective q
  have hm : g⁻¹*s ∈ H := QuotientGroup.eq.mp hq.symm
  let x : H := ⟨g⁻¹*s,hm⟩
  have cases₂ : ∀ t : Multiplicative (ZMod 2), t = 1 ∨ t = Multiplicative.ofAdd 1 :=
    by decide +kernel
  rcases cases₂ (χ x) with hx | hx
  · left
    exact (QuotientGroup.eq.mpr ((next_mem H χ _ hm).mpr hx)).symm
  · right
    symm
    rw [QuotientGroup.eq,mul_inv_rev,mul_assoc]
    have ht : χ (a⁻¹*x) = 1 := by rw [map_mul,map_inv,hx,ha,inv_mul_cancel]
    exact (next_mem H χ _ (a⁻¹*x).property).mpr ht

theorem distinct (ha : χ a = Multiplicative.ofAdd 1) (g : G) :
    (QuotientGroup.mk g : G ⧸ nextSubgroup H χ) ≠ QuotientGroup.mk (g*a.val) := by
  rw [Ne,QuotientGroup.eq,inv_mul_cancel_left,next_mem H χ _ a.property]
  change χ a ≠ 1
  rw [ha]
  decide

end
end Ihara.Cosets
