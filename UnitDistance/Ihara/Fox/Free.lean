module

public import UnitDistance.Ihara.Fox.Basic
public import UnitDistance.Ihara.Ranks.Derivative
public import UnitDistance.BinaryTower.PresentedRing
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# Last-letter evaluation on the free algebra

A linear functional `u` on the space of rows assigns a value to every
letter at every argument in `B`. Reading the derivative after left
multiplication is the resulting derivation before passing to relations.
-/

namespace UnitDistance.Ihara.Fox
open UnitDistance.BinaryTower.Presentation Ranks Module
open scoped Classical TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {k B ι : Type} [Field k] [Algebra (ZMod 2) k] [Ring B]
  [Algebra k B] [Algebra (ZMod 2) B]

/-- The presentation map followed by extension of scalars. -/
def embed (k : Type) [Field k] [Algebra (ZMod 2) k] (R : Set (Free ι)) :
    Free ι →ₐ[ZMod 2] (k ⊗[ZMod 2] AlgebraOf R) :=
  Algebra.TensorProduct.includeRight.comp (project R)

variable (R : Set (Free ι))
  (ε : (k ⊗[ZMod 2] AlgebraOf R) →ₐ[k] k)
  (φ : (k ⊗[ZMod 2] AlgebraOf R) →ₐ[k] B)
  (hε : ∀ i, ε ((1 : k) ⊗ₜ[ZMod 2] gen R i) = 0)
  (x : ι → B) (hx : ∀ i, φ ((1 : k) ⊗ₜ[ZMod 2] gen R i) = x i)

theorem embed_X (i : ι) : embed k R (X i) = (1 : k) ⊗ₜ[ZMod 2] gen R i := rfl

theorem embed_zero {p : Free ι} (hp : p ∈ R) : embed k R p = 0 := by
  change (1 : k) ⊗ₜ[ZMod 2] project R p = 0
  rw [vanishes R hp,TensorProduct.tmul_zero]

/-- It suffices to check a linear identity on images of free polynomials. -/
theorem tensor_induction {R : Set (Free ι)}
    {P : (k ⊗[ZMod 2] AlgebraOf R) → Prop} (a : k ⊗[ZMod 2] AlgebraOf R)
    (base : ∀ p, P (embed k R p))
    (add : ∀ a b, P a → P b → P (a + b))
    (smul : ∀ (c : k) a, P a → P (c • a)) : P a := by
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => exact add a b ha hb
  | tmul c a =>
    obtain ⟨p,rfl⟩ := onto R a
    have he : c ⊗ₜ[ZMod 2] project R p = c • embed k R p := by
      change _ = c • ((1 : k) ⊗ₜ[ZMod 2] project R p)
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [he]
    exact smul c _ (base p)

omit [Algebra k B] [Algebra (ZMod 2) B] in
private theorem hom_ext (q₁ q₂ : Free ι →+* B) (hq : ∀ i, q₁ (X i) = q₂ (X i))
    (p : Free ι) : q₁ p = q₂ p := by
  have hp : p ∈ level X 0 := by rw [all_words]; trivial
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨w,hw,rfl⟩ := hp
    clear hw
    induction w with
    | nil => rw [nil,map_one,map_one]
    | cons i w ih => rw [cons,map_mul,map_mul,hq,ih]
  | zero => rw [map_zero,map_zero]
  | add a b _ _ ha hb => rw [map_add,map_add,ha,hb]
  | smul c a _ ha =>
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl|rfl
    · rw [zero_smul,map_zero,map_zero]
    · rwa [one_smul]

include hx in
theorem eval_image (p : Free ι) : φ (embed k R p) = eval x p := by
  apply hom_ext (φ.toRingHom.comp (embed k R).toRingHom) (eval x).toRingHom _ p
  intro i
  change φ (embed k R (X i)) = eval x (X i)
  rw [embed_X,hx,eval_X]

include hε in
theorem eval_augmentation (p : Free ι) :
    ε (embed k R p) = algebraMap (ZMod 2) k (eval (0 : ι → ZMod 2) p) := by
  apply hom_ext (ε.toRingHom.comp (embed k R).toRingHom)
    ((algebraMap (ZMod 2) k).comp (eval (0 : ι → ZMod 2)).toRingHom) _ p
  intro i
  change ε (embed k R (X i)) = algebraMap (ZMod 2) k (eval (0 : ι → ZMod 2) (X i))
  rw [embed_X,hε,eval_X,Pi.zero_apply,map_zero]

variable (u : Dual k (ι → B))

/-- Split off the last letter and read the remaining row against `u`. -/
def onFree : Free ι →ₗ[ZMod 2] (B →ₗ[k] k) where
  toFun p := u.comp (multiply k (D x p))
  map_add' p q := by
    apply LinearMap.ext
    intro b
    change u (multiply k (D x (p + q)) b) =
      u (multiply k (D x p) b) + u (multiply k (D x q) b)
    rw [← map_add]
    congr 1
    funext j
    change b * D x (p + q) j = b * D x p j + b * D x q j
    rw [map_add,Pi.add_apply,mul_add]
  map_smul' c p := by
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl|rfl
    · apply LinearMap.ext
      intro b
      simp [multiply,LinearMap.comp_apply]
      exact map_zero u
    · simp

theorem onFree_apply (p : Free ι) (b : B) :
    onFree x u p b = u (multiply k (D x p) b) := rfl

theorem onFree_one (b : B) : onFree x u 1 b = 0 := by
  rw [onFree_apply,D_one]
  exact (congrArg u (show multiply k (0 : ι → B) b = 0 from
    funext fun _ => mul_zero _)).trans (map_zero u)

theorem onFree_X (i : ι) (b : B) : onFree x u (X i) b = u (Pi.single i b) := by
  rw [onFree_apply]
  congr 1
  funext j
  change b * D x (X i) j = (Pi.single i b : ι → B) j
  by_cases h : j = i <;> simp [D_X,h]

include hε hx in
theorem onFree_mul (p q : Free ι) (b : B) :
    onFree x u (p*q) b = onFree x u q (b * φ (embed k R p)) +
      ε (embed k R q) * onFree x u p b := by
  rw [onFree_apply,onFree_apply,onFree_apply,eval_image R φ x hx,eval_augmentation R ε hε]
  have h : multiply k (D x (p*q)) b =
      multiply k (D x q) (b * eval x p) +
      algebraMap (ZMod 2) k (eval (0 : ι → ZMod 2) q) • multiply k (D x p) b := by
    funext j
    change b * D x (p*q) j = b * eval x p * D x q j +
      algebraMap (ZMod 2) k (eval (0 : ι → ZMod 2) q) • (b * D x p j)
    rw [D_mul,mul_add,← mul_assoc]
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1)
      (eval (0 : ι → ZMod 2) q) with he|he <;> simp [he]
  rw [h,map_add,map_smul,smul_eq_mul]

end
end UnitDistance.Ihara.Fox
