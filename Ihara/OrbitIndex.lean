module

public import Ihara.Inertia

@[expose] public section

/-!
# Residue multiplicities

The inertia orbits in a P-orbit through x are parametrized by cosets
of the image of the stabilizer of x in the residue group.
-/

namespace Ihara.Inertia
noncomputable section
set_option autoImplicit false
open Tuples

variable {P G Q : Type} [Group P] [Group G] [Group Q]
    (f : P →* G) (α : P →* Q) (X : Type) [MulAction G X]

def image (x : X) : Subgroup Q := ((MulAction.stabilizer G x).comap f).map α

theorem image_iff (x : X) (v : Q) :
    v ∈ image f α X x ↔ ∃ u, f u • x = x ∧ α u = v := Iff.rfl

theorem coset_iff (x : X) (u v : P) :
    orbit f α X (f u • x) = orbit f α X (f v • x) ↔
    u⁻¹ * v ∈ (image f α X x).comap α := by
  rw [orbit_eq,Subgroup.mem_comap,image_iff]
  constructor
  · rintro ⟨t,ht,he⟩
    refine ⟨u⁻¹ * (t⁻¹ * v),?_,?_⟩
    · rw [map_mul,map_mul,map_inv,map_inv,mul_smul,mul_smul,← he,
        inv_smul_smul,inv_smul_smul]
    · rw [map_mul,map_mul,map_inv α t,MonoidHom.mem_ker.mp ht,inv_one,one_mul,map_mul]
  · rintro ⟨a,ha,he⟩
    refine ⟨v*(a⁻¹*u⁻¹),MonoidHom.mem_ker.mpr ?_,?_⟩
    · rw [map_mul,map_mul,map_inv,he,map_mul,map_inv,mul_inv_rev,inv_inv,
        mul_assoc,mul_inv_cancel,mul_one,mul_inv_cancel]
    · rw [map_mul,map_mul,map_inv,map_inv,mul_smul,mul_smul,inv_smul_smul,
        inv_smul_eq_iff.mpr ha.symm]

variable {F Ψ : Type} [Field F] [Field Ψ] [Algebra F Ψ]
    (e : Gal(Ψ/F) →* P) (he : Function.Surjective e)

def classify (he : Function.Surjective e) : Orbit f α X → Branch (f.comp e) X :=
  Quotient.lift (branch (f.comp e) X) (by
    rintro x _ ⟨u,_,rfl⟩
    obtain ⟨σ,rfl⟩ := he u
    exact (branch_eq _ _ _ _).mpr ⟨σ,rfl⟩)

include he

theorem classify_orbit (x : X) :
    classify f α X e he (orbit f α X x) = branch (f.comp e) X x := rfl

theorem classify_translate (u : P) (j : Branch (f.comp e) X) :
    classify f α X e he (orbit f α X (f u • point (f.comp e) X j)) = j := by
  obtain ⟨σ,rfl⟩ := he u
  exact (branch_smul _ _ σ _).trans (branch_point _ _ j)

theorem representative (t : Orbit f α X) (j : Branch (f.comp e) X)
    (h : classify f α X e he t = j) :
    ∃ u, orbit f α X (f u • point (f.comp e) X j) = t := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep t
  subst j
  obtain ⟨σ,hσ⟩ := covers (f.comp e) X x
  exact ⟨e σ,congrArg (orbit f α X) hσ⟩

theorem fibre_index (hα : Function.Surjective α) (j : Branch (f.comp e) X) :
    Nat.card {t // classify f α X e he t = j} =
      (image f α X (point (f.comp e) X j)).index := by
  let x := point (f.comp e) X j
  let B := (image f α X x).comap α
  let Z := {t // classify f α X e he t = j}
  let b : P ⧸ B → Z :=
    Quotient.lift (fun u => (⟨orbit f α X (f u • x),classify_translate f α X e he u j⟩ : Z))
      (fun u v huv => Subtype.ext ((coset_iff f α X x u v).mpr
        (QuotientGroup.leftRel_apply.mp huv)))
  have hb : Function.Bijective b := by
    constructor
    · intro u v huv
      obtain ⟨s,rfl⟩ := QuotientGroup.mk_surjective u
      obtain ⟨t,rfl⟩ := QuotientGroup.mk_surjective v
      exact QuotientGroup.eq.mpr ((coset_iff f α X x s t).mp (congrArg Subtype.val huv))
    · rintro ⟨t,ht⟩
      obtain ⟨u,hu⟩ := representative f α X e he t j ht
      exact ⟨QuotientGroup.mk u,Subtype.ext hu⟩
  exact (Nat.card_congr (Equiv.ofBijective b hb).symm).trans
    ((image f α X x).index_comap_of_surjective hα)

end
end Ihara.Inertia
