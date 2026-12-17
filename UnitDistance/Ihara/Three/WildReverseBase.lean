module

public import UnitDistance.GroupAugmentation
public import Mathlib.Algebra.Algebra.Opposite

@[expose] public section

/-!
# Inversion on a group algebra

The map induced by inversion takes values in the opposite algebra.
It is involutive and preserves augmentation. Applying it simultaneously
to an action and its coefficient algebra preserves the spanning property.
-/
namespace UnitDistance.Ihara.Three.Reversal
open UnitDistance.GroupAugmentation MulOpposite
set_option autoImplicit false
noncomputable section

variable {M G P X Y : Type} [Group G] [Group P] [Field M] [Ring X] [Ring Y]
    [Algebra M X] [Algebra M Y]

def inverse (p : G →* X) : G →* Xᵐᵒᵖ where
  toFun g := op (p g⁻¹)
  map_one' := by rw [inv_one,map_one,op_one]
  map_mul' a b := by rw [mul_inv_rev,map_mul,op_mul]

def pull (e : Y ≃ₐ[M] Xᵐᵒᵖ) (p : G →* X) : G →* Y :=
  e.symm.toAlgHom.toMonoidHom.comp (inverse p)

theorem pull_apply (e : Y ≃ₐ[M] Xᵐᵒᵖ) (p : G →* X) (g : G) :
    pull e p g = e.symm (op (p g⁻¹)) := rfl

theorem pull_span (e : Y ≃ₐ[M] Xᵐᵒᵖ) (p : G →* X)
    (h : Submodule.span M (Set.range p) = ⊤) :
    Submodule.span M (Set.range (pull e p)) = ⊤ := by
  let f : X ≃ₗ[M] Y := (opLinearEquiv M).trans e.symm.toLinearEquiv
  have he : Set.range (pull e p) = f.toLinearMap '' Set.range p := by
    ext y
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨_,⟨g⁻¹,rfl⟩,rfl⟩
    rintro ⟨_,⟨g,rfl⟩,rfl⟩
    exact ⟨g⁻¹,by rw [pull_apply,inv_inv]; rfl⟩
  rw [he,← Submodule.map_span,h,Submodule.map_top,LinearMap.range_eq_top]
  exact f.surjective

def character (e : Y ≃ₐ[M] Xᵐᵒᵖ) (η : X →ₐ[M] M) : Y →ₐ[M] M :=
  (η.fromOpposite (fun _ _ => Commute.all _ _)).comp e.toAlgHom

theorem character_apply (e : Y ≃ₐ[M] Xᵐᵒᵖ) (η : X →ₐ[M] M) (y : Y) :
    character e η y = η (unop (e y)) := rfl

variable (M P)

def twist : A M P →ₐ[M] (A M P)ᵐᵒᵖ :=
  MonoidAlgebra.lift M _ P (inverse
    (show P →* A M P from ⟨⟨delta M,delta_one M P⟩,fun a b => (delta_mul M P a b).symm⟩))

def untwist : (A M P)ᵐᵒᵖ →ₐ[M] A M P := AlgHom.opComm (twist M P)

theorem twist_delta (g : P) :
    twist M P (delta M g) = op (delta M g⁻¹) := by
  rw [twist,delta,MonoidAlgebra.lift_single,one_smul]
  rfl

theorem untwist_op (x : A M P) : untwist M P (op x) = unop (twist M P x) := rfl

theorem twist_untwist (x : A M P) : twist M P (untwist M P (op x)) = op x := by
  have he : (untwist M P).comp (twist M P) = AlgHom.id M (A M P) := by
    apply (MonoidAlgebra.lift M _ P).symm.injective
    apply MonoidHom.ext
    intro g
    change untwist M P (twist M P (delta M g)) = delta M g
    rw [twist_delta,untwist_op,twist_delta,inv_inv,unop_op]
  exact congrArg op (DFunLike.congr_fun he x)

theorem untwist_mem {x : A M P} (hx : x ∈ power M P 1) :
    untwist M P (op x) ∈ power M P 1 := by
  let η := augmentation M P
  have he : (η.fromOpposite (fun _ _ => Commute.all _ _)).comp (twist M P) = η := by
    apply (MonoidAlgebra.lift M _ P).symm.injective
    apply MonoidHom.ext
    intro g
    change augmentation M P (unop (twist M P (delta M g))) = augmentation M P (delta M g)
    rw [twist_delta,unop_op,augmentation_delta,augmentation_delta]
  rw [power_one,LinearMap.mem_ker] at hx ⊢
  exact (DFunLike.congr_fun he x).trans hx

end
end UnitDistance.Ihara.Three.Reversal
