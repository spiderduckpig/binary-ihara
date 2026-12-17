module

public import UnitDistance.Ihara.Higher.Cutoff
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

/-!
# Recognizing linear observations on the global quotient

A scalar function descends if every two-sided translate at a local group
comes from a linear form on its prescribed algebra. Allowing both translates
is essential because the global algebra need not be commutative.
-/
namespace UnitDistance.Ihara.Higher
open GroupAugmentation Module
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {k G I : Type} [Field k] [Group G] {P : I → Type} [∀ i, Group (P i)]

def extendValues (h : G → k) : A k G →ₗ[k] k :=
  (Finsupp.linearCombination k h).comp (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

@[simp] theorem extendValues_delta (h : G → k) (g : G) : extendValues h (delta k g) = h g := by
  simp [extendValues,delta]

namespace Envelope
variable (f : ∀ i, P i →* G) (M : ∀ i, Model k (P i)) (h : G → k)

def Reads : Prop :=
  ∀ i x y, ∃ ℓ : (M i).R →ₗ[k] k, ∀ p, ℓ (group (M i).π p) = h (x * f i p * y)

theorem translate (hr : Reads f M h) (i : I) (x y : G) :
    ∃ ℓ : (M i).R →ₗ[k] k, ∀ a : A k (P i),
      ℓ ((M i).π a) = extendValues h (delta k x * induced k _ (f i) a * delta k y) := by
  obtain ⟨ℓ,hℓ⟩ := hr i x y
  refine ⟨ℓ,fun a => ?_⟩
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ ha hb => rw [map_add,map_add,ha,hb,map_add,mul_add,add_mul,map_add]
  | single g c =>
    rw [show MonoidAlgebra.single g c = c • delta k g by simp [delta],map_smul,map_smul,
      map_smul,induced_delta,mul_smul_comm,smul_mul_assoc,map_smul,delta_mul,delta_mul,
      extendValues_delta,basis_eq,hℓ]

theorem translate_vanish (hr : Reads f M h) (i : I) (a : A k (P i)) (ha : (M i).π a = 0)
    (x y : A k G) : extendValues h (x * induced k _ (f i) a * y) = 0 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => rw [add_mul,add_mul,map_add,hx,hy,add_zero]
  | single g c =>
    rw [show MonoidAlgebra.single g c = c • delta k g by simp [delta],
      smul_mul_assoc,smul_mul_assoc,map_smul]
    suffices hh : extendValues h (delta k g * induced k _ (f i) a * y) = 0 by rw [hh,smul_zero]
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hx hy => rw [mul_add,map_add,hx,hy,add_zero]
    | single u t =>
      obtain ⟨ℓ,hℓ⟩ := translate f M h hr i g u
      rw [show MonoidAlgebra.single u t = t • delta k u by simp [delta],
        mul_smul_comm,map_smul,← hℓ,ha,map_zero,smul_zero]

theorem factors (hr : Reads f M h) : ∃ ℓ : B f M →ₗ[k] k, eval (q f M) ℓ = h := by
  have zero : ideal f M ≤ (extendValues h).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,a,ha,x,y,rfl⟩
    exact translate_vanish f M h hr i a ha x y
  obtain ⟨ℓ,hℓ⟩ := descend_linear (q f M).toLinearMap (onto f M) (extendValues h)
    (fun _ ha => zero ((kernel f M).mp ha))
  refine ⟨ℓ,funext fun g => ?_⟩
  exact (hℓ (delta k g)).trans (extendValues_delta h g)

theorem diff_old (hr : Reads f M h) {n : ℕ}
    (hh : ∀ g, _root_.Ihara.diff (_root_.Ihara.shift k G) g h ∈ U (q f M) n) :
    _root_.Ihara.coboundary k G h ∈ old (q f M) n := by
  obtain ⟨ℓ,he⟩ := factors f M h hr
  refine ⟨h,(mem_U _).mpr ⟨ℓ,diff_vanish _ (onto f M) ?_,fun g => congrFun he g⟩,rfl⟩
  rwa [he]

end Envelope
end
end UnitDistance.Ihara.Higher
