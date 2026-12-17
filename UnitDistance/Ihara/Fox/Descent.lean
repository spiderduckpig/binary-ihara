module

public import UnitDistance.Ihara.Fox.Free

@[expose] public section

/-!
# Descending the last-letter rule

The two-sided ideal introduces no additional equations on the functional.
Both maps out of the presentation kill a relation, so the product rule
on a multiple `a * r * b` only reads left multiples of the row for `r`.
-/

namespace UnitDistance.Ihara.Fox
open UnitDistance.BinaryTower.Presentation Ranks Module
open scoped Classical TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {k B ι : Type} [Field k] [Algebra (ZMod 2) k] [Ring B]
  [Algebra k B] [Algebra (ZMod 2) B]

/-- All constraints on a functional on the row space at cutoff `n`. -/
def kernelRows (R : Set (Free ι)) (x : ι → B) (F : ℕ → Submodule k B) (n : ℕ) :
    Submodule k (ι → B) :=
  W F n ⊔ ⨆ p ∈ R, row k (D x p)

variable (R : Set (Free ι))
  (ε : (k ⊗[ZMod 2] AlgebraOf R) →ₐ[k] k)
  (φ : (k ⊗[ZMod 2] AlgebraOf R) →ₐ[k] B)
  (F : ℕ → Submodule k B) (hF : Filtered F)
  (hε : ∀ i, ε ((1 : k) ⊗ₜ[ZMod 2] gen R i) = 0)
  (x : ι → B) (hx : ∀ i, φ ((1 : k) ⊗ₜ[ZMod 2] gen R i) = x i)
  (n : ℕ) (u : Dual k (ι → B))
  (hu : kernelRows R x F n ≤ LinearMap.ker u)

include hε hx hu in
theorem onFree_ideal : ideal R ≤ LinearMap.ker (onFree x u) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,r,b,hr,rfl⟩
  have hr0 (z : B) : onFree x u r z = 0 := by
    have hrow : row k (D x r) ≤ kernelRows R x F n :=
      le_sup_of_le_right (le_iSup₂_of_le r hr le_rfl)
    exact hu (hrow (mem_row z))
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro z
  rw [onFree_mul R ε φ hε x hx,onFree_mul R ε φ hε x hx,
    map_mul (embed k R),embed_zero R hr,mul_zero,map_zero φ,mul_zero,
    map_zero (onFree x u b),map_zero ε,hr0,zero_mul,zero_add,zero_add,mul_zero,
    LinearMap.zero_apply]

include hε hx hu in
/-- Factor over the binary presentation before extending scalars. -/
theorem exists_lift :
    ∃ d : (k ⊗[ZMod 2] AlgebraOf R) →ₗ[k] (B →ₗ[k] k),
      ∀ p, d (embed k R p) = onFree x u p := by
  obtain ⟨s,hs⟩ := (project R).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (onto R))
  let g := (onFree x u).comp s
  refine ⟨g.liftBaseChange k,?_⟩
  intro p
  change g.liftBaseChange k ((1 : k) ⊗ₜ[ZMod 2] project R p) = _
  rw [LinearMap.liftBaseChange_one_tmul]
  have he : project R (s (project R p)) = project R p :=
    DFunLike.congr_fun hs (project R p)
  have hz := onFree_ideal R ε φ F hε x hx n u hu ((relation R).mp he)
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero] at hz
  exact hz

include hF hε hx hu in
theorem exists_derivation :
    ∃ d : Der ε φ F n, ∀ p, d.val (embed k R p) = onFree x u p := by
  obtain ⟨d,hd⟩ := exists_lift R ε φ F hε x hx n u hu
  refine ⟨⟨d,?_⟩,hd⟩
  constructor
  · intro a a' b
    induction a using tensor_induction with
    | add a c ha hc =>
      simp only [add_mul,map_add,LinearMap.add_apply,ha,hc,mul_add,add_add_add_comm]
    | smul c a ha =>
      simp only [smul_mul_assoc,map_smul,LinearMap.smul_apply,ha,mul_smul_comm,smul_add]
    | base p =>
      induction a' using tensor_induction with
      | add a c ha hc =>
        simp only [mul_add,map_add,LinearMap.add_apply,ha,hc,add_mul,add_add_add_comm]
      | smul c a ha =>
        simp only [mul_smul_comm,map_smul,LinearMap.smul_apply,ha,smul_mul_assoc,smul_add]
      | base q =>
        rw [← map_mul,hd,hd,hd,onFree_mul R ε φ hε x hx]
  · intro a b hb
    induction a using tensor_induction with
    | add a c ha hc => rw [map_add,LinearMap.add_apply,ha,hc,zero_add]
    | smul c a ha => rw [map_smul,LinearMap.smul_apply,ha,smul_zero]
    | base p =>
      rw [hd,onFree_apply]
      apply hu
      apply (show W F n ≤ kernelRows R x F n from le_sup_left)
      apply mem_W.mpr
      intro i
      exact hF.mul hb (show D x p i ∈ F 0 by rw [hF.whole]; trivial)

end
end UnitDistance.Ihara.Fox
