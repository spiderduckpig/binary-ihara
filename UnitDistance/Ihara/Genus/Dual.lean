module

public import Ihara.TwoSheets
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Dual coordinates on a two-sheeted set

The two evaluations of the primitive differ by one. In characteristic
two the bases (1,z) and (1+z,1) are dual for the sum of products on the
two lifts, even if the local action is trivial.
-/
namespace UnitDistance.Ihara.Genus
open _root_.Ihara.Tuples
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {k V W J : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]

def single (k V : Type) [Field k] [AddCommGroup V] [Module k V] :
    (Unit → V) ≃ₗ[k] V where
  toFun x := x ()
  invFun v _ := v
  left_inv x := by funext i; cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pair (A : (J → V) ≃ₗ[k] W) : ((J ⊕ J) → V) ≃ₗ[k] W × W where
  toFun x := (A (x ∘ Sum.inl), A (x ∘ Sum.inr))
  invFun u := Sum.elim (A.symm u.1) (A.symm u.2)
  left_inv x := by
    funext j
    cases j <;> simp
  right_inv u := by
    change (A (A.symm u.1), A (A.symm u.2)) = u
    rw [A.apply_symm_apply,A.apply_symm_apply]
  map_add' x y := Prod.ext
    (map_add A (x ∘ Sum.inl) (y ∘ Sum.inl)) (map_add A (x ∘ Sum.inr) (y ∘ Sum.inr))
  map_smul' c x := Prod.ext (map_smul A c (x ∘ Sum.inl)) (map_smul A c (x ∘ Sum.inr))

def shear (k V : Type) [Field k] [AddCommGroup V] [Module k V] :
    (V × V) ≃ₗ[k] V × V where
  toFun x := (x.1+x.2,x.1)
  invFun x := (x.2,x.1-x.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := Prod.ext (add_add_add_comm _ _ _ _) rfl
  map_smul' c x := Prod.ext (smul_add c x.1 x.2).symm rfl

def dualPair (A : (J → V) ≃ₗ[k] W) : ((J ⊕ J) → V) ≃ₗ[k] W × W :=
  (pair A).trans (shear k W)

variable {F Ψ G X Y : Type} [Field F] [Field Ψ] [Algebra F Ψ] [Group G]
    {r : Gal(Ψ/F) →* G} [MulAction G X] [MulAction G Y]
    [CharP Ψ 2] [Fintype X] [Fintype Y] [Fintype J]

theorem binary_identity (a b c d z : Ψ) :
    (a+b*z) * (c+d+c*z) + (a+b*(z+1)) * (c+d+c*(z+1)) = a*c + b*d := by
  have h : (2:Ψ) = 0 := by simpa using CharP.cast_eq_zero Ψ 2
  linear_combination (a*c+a*d+a*c*z+b*c*z^2+2*b*c*z+b*d*z+b*c) * h

theorem double_dot (D : Double r X Y) (a b c d : space r X) :
    ∑ y, (D.equiv (a,b)).val y * (D.equiv (c+d,c)).val y =
      (∑ x, a.val x * c.val x) + ∑ x, b.val x * d.val x := by
  rw [← Finset.sum_fiberwise Finset.univ D.π,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  obtain ⟨u,v,hu,hv,hz,h⟩ := D.fibre x
  have hne : u ≠ v := by
    intro he
    rw [he] at hz
    exact one_ne_zero (add_left_cancel ((add_zero _).trans hz)).symm
  have hf : Finset.univ.filter (fun y => D.π y = x) = {u,v} := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    exact ⟨h y,fun he => he.elim (fun hy => hy.symm ▸ hu) (fun hy => hy.symm ▸ hv)⟩
  rw [hf,Finset.sum_pair hne]
  simp only [D.equiv_apply,hu,hv,hz]
  exact binary_identity (a.val x) (b.val x) (c.val x) (d.val x) (D.z.val u)

def Paired (A B : (J → F) ≃ₗ[F] space r X) : Prop :=
  ∀ x y, ∑ q, (A x).val q * (B y).val q = algebraMap F Ψ (∑ j, x j * y j)

theorem Paired.step {A B : (J → F) ≃ₗ[F] space r X} (h : Paired A B)
    (D : Double r X Y) :
    Paired ((pair A).trans D.equiv) ((dualPair B).trans D.equiv) := by
  intro x y
  rw [Fintype.sum_sum_type,map_add]
  exact (double_dot D (A (x ∘ Sum.inl)) (A (x ∘ Sum.inr))
    (B (y ∘ Sum.inl)) (B (y ∘ Sum.inr))).trans
    (congrArg₂ (· + ·) (h _ _) (h _ _))

end
end UnitDistance.Ihara.Genus
