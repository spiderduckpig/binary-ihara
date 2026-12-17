module

public import UnitDistance.Ihara.Three.Reverse
public import Mathlib.Algebra.Algebra.Opposite

@[expose] public section

/-!
# The scalar extension of the reversed presentation

Both comparison maps descend from free evaluation and extend over
the tensor product. They undo each other on every pure tensor by
involutivity of word reversal, without a dimension argument.
-/

namespace UnitDistance.Ihara.Three
open UnitDistance.BinaryTower.Presentation
open MulOpposite
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {ι : Type} {R S : Set (Free ι)}

namespace Reversal

/-- A relation in the source must reverse to a relation in the target. -/
def quotientMap (h : ∀ p ∈ R, rev p ∈ S) :
    AlgebraOf R →ₐ[k] (AlgebraOf S)ᵐᵒᵖ :=
  descend R (eval (fun i => op (gen S i))) (by
    intro p hp
    have he := eval_op (gen S) (rev p)
    rwa [rev_rev,eval_project,vanishes S (h p hp),op_zero] at he)

theorem quotientMap_project (h : ∀ p ∈ R, rev p ∈ S) (p : Free ι) :
    quotientMap h (project R p) = op (project S (rev p)) := by
  rw [quotientMap,descend_apply]
  simpa only [rev_rev,eval_project] using eval_op (gen S) (rev p)

variable (M : Type) [Field M] [Algebra k M]

def scalarMap (h : ∀ p ∈ R, rev p ∈ S) :
    (M ⊗[k] AlgebraOf R) →ₐ[M] (M ⊗[k] AlgebraOf S)ᵐᵒᵖ :=
  Algebra.TensorProduct.lift (Algebra.ofId M _)
    ((AlgHom.op (Algebra.TensorProduct.includeRight : AlgebraOf S →ₐ[k] M ⊗[k] AlgebraOf S)).comp
      (quotientMap h))
    (fun _ _ => Algebra.commutes _ _)

theorem scalarMap_tmul (h : ∀ p ∈ R, rev p ∈ S) (a : M) (p : Free ι) :
    scalarMap M h (a ⊗ₜ[k] project R p) = op (a ⊗ₜ[k] project S (rev p)) := by
  have he : scalarMap M h ((1 : M) ⊗ₜ[k] project R p) =
      op ((1 : M) ⊗ₜ[k] project S (rev p)) := by
    change (Algebra.ofId M (M ⊗[k] AlgebraOf S)ᵐᵒᵖ) 1 *
      op ((1 : M) ⊗ₜ[k] unop (quotientMap h (project R p))) = _
    rw [map_one,one_mul,quotientMap_project,unop_op]
  have hs (b : Set (Free ι)) (z : AlgebraOf b) :
      a ⊗ₜ[k] z = a • ((1 : M) ⊗ₜ[k] z) := by
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  rw [hs R,hs S,map_smul,he]
  rfl

theorem twice (h : ∀ p ∈ R, rev p ∈ S) (h' : ∀ p ∈ S, rev p ∈ R)
    (z : M ⊗[k] AlgebraOf R) :
    unop (scalarMap M h' (unop (scalarMap M h z))) = z := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,unop_add,map_add,unop_add,ha,hb]
  | tmul a z =>
    obtain ⟨p,rfl⟩ := onto R z
    rw [scalarMap_tmul,unop_op,scalarMap_tmul,unop_op,rev_rev]

theorem from_image (R : Set (Free ι)) : ∀ p ∈ rev '' R, rev p ∈ R := by
  rintro _ ⟨p,hp,rfl⟩
  rwa [rev_rev]

end Reversal
open Reversal

variable (M : Type) [Field M] [Algebra k M]

/-- Scalar extension of a binary presentation with reversed defining relations. -/
def presentedReverseEquiv (R : Set (Free ι)) :
    (M ⊗[k] AlgebraOf (rev '' R)) ≃ₐ[M] (M ⊗[k] AlgebraOf R)ᵐᵒᵖ := by
  have h := from_image R
  have h' : ∀ p ∈ R, rev p ∈ rev '' R := fun p hp => ⟨p,hp,rfl⟩
  refine AlgEquiv.ofAlgHom (scalarMap M h) (AlgHom.opComm (scalarMap M h')) ?_ ?_
  · exact AlgHom.ext fun z => unop_injective (twice M h' h (unop z))
  · exact AlgHom.ext (twice M h h')

theorem presentedReverseEquiv_tmul (R : Set (Free ι)) (a : M) (p : Free ι) :
    presentedReverseEquiv M R (a ⊗ₜ[k] project (rev '' R) p) =
      op (a ⊗ₜ[k] project R (rev p)) := by
  have h := from_image R
  exact scalarMap_tmul M h a p

variable (d : ℕ) (C : High.Cut) (N r : ℕ)

/-- The reversed Taylor algebra is the opposite of the original algebra. -/
def reverseEquiv : Space M d C N r ≃ₐ[M] (High.Cycling.Space M d C N r)ᵐᵒᵖ :=
  presentedReverseEquiv M (High.Cycling.constraints d C N (2^r))

@[simp] theorem reverseEquiv_single (i : Fin (d+2)) :
    reverseEquiv M d C N r (singleLetter M d C N r i) =
      op (High.Cycling.singleLetter M d C N r i) := by
  have he := presentedReverseEquiv_tmul M (High.Cycling.constraints d C N (2^r)) 1 (X i)
  rw [rev_X] at he
  exact he

@[simp] theorem reverseEquiv_symm_single (i : Fin (d+2)) :
    (reverseEquiv M d C N r).symm (op (High.Cycling.singleLetter M d C N r i)) =
      singleLetter M d C N r i := by
  rw [← reverseEquiv_single,AlgEquiv.symm_apply_apply]

end
end UnitDistance.Ihara.Three
