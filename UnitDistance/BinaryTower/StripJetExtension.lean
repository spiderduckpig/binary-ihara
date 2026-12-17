module

public import UnitDistance.BinaryTower.StripJetDescent

/-! Extension of the degree-zero, degree-one and ordered degree-two
readings to the scalar fields of the representations. -/

@[expose] public section

namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

open scoped TensorProduct Classical
open Slope Slope.Weights Module Finset
noncomputable section

namespace Reading
variable (M : Type) [Field M] [Algebra k M]

variable {d : ℕ} {C : Cut} {H : ℕ}
local notation "I" => Fin (d+2)

theorem laws (hc : C.firstBound = true) (i j : I) (h : i ≠ j) (a b : D d C 2 H) :
    constant d C H (a*b) = constant d C H a * constant d C H b ∧
    (∀ l, first d C H l (a*b) =
      constant d C H a * first d C H l b + first d C H l a * constant d C H b) ∧
    mixed d C H hc i j h (a*b) = constant d C H a * mixed d C H hc i j h b +
      mixed d C H hc i j h a * constant d C H b + first d C H i a * first d C H j b := by
  obtain ⟨a,rfl⟩ := onto (constraints d C 2 H) a
  obtain ⟨b,rfl⟩ := onto (constraints d C 2 H) b
  simp only [← map_mul,constant_read,first_read,mixed_read]
  exact ⟨(product a b).1,(product a b).2.1,(product a b).2.2 i j⟩

variable {R : Type} [Ring R] [Algebra k R]

def out (l : R →ₗ[k] k) : Ext M R →ₗ[M] M :=
  extendForm ((Algebra.ofId k M).toLinearMap.comp l)

theorem out_tmul (l : R →ₗ[k] k) (a : M) (x : R) :
    out M l (a ⊗ₜ[k] x) = a * algebraMap k M (l x) := rfl

theorem out_single (l : R →ₗ[k] k) (x : R) :
    out M l (coeR M _ x) = algebraMap k M (l x) := by
  change (1:M) * algebraMap k M (l x) = _
  rw [one_mul]

variable (d C H)
abbrev ε := out M (constant d C H)
abbrev tangent (i : ℕ) := out M (first d C H (idx d i))

theorem ε_one : ε M d C H 1 = 1 := by
  have h : constant d C H 1 = 1 := by
    rw [← map_one (project (constraints d C 2 H)),constant_read,read_one,ite_eq_left rfl]
  rw [ε,← map_one (coeR M (D d C 2 H)),out_single,h,map_one]

theorem tangent_alpha (i j : ℕ) :
    tangent M d C H i (coeR M _ (orbit H (letters d C 2 H) j)) =
      if i % (d+1) = j % (d+1) then 1 else 0 := by
  let p := project (constraints d C 2 H)
  have he : orbit H (letters d C 2 H) j = p (orbit H X j) :=
    (congrFun (mapped p.toRingHom X (H:=H)) j).symm
  rw [tangent,out_single,he,first_read,orbit_first]
  simp [idx,Fin.ext_iff,apply_ite (algebraMap k M)]

variable {M d C H}

theorem laws_ext (hc : C.firstBound = true) (i j : I) (h : i ≠ j)
    (a b : Ext M (D d C 2 H)) :
    let e := ε M d C H
    let f := fun l => out M (first d C H l)
    let m := out M (mixed d C H hc i j h)
    e (a*b) = e a * e b ∧
    (∀ l, f l (a*b) = e a * f l b + f l a * e b) ∧
    m (a*b) = e a * m b + m a * e b + f i a * f j b := by
  dsimp only [ε]
  induction a using TensorProduct.inductionOn with
  | add a c ha hc =>
    simp only [add_mul,map_add,ha.1,hc.1,ha.2.1,hc.2.1,ha.2.2,hc.2.2]
    refine ⟨trivial,fun l => ?_,?_⟩ <;> ring
  | tmul a x =>
    induction b using TensorProduct.inductionOn with
    | add b c hb hc =>
      simp only [mul_add,map_add,hb.1,hc.1,hb.2.1,hc.2.1,hb.2.2,hc.2.2]
      refine ⟨trivial,fun l => ?_,?_⟩ <;> ring
    | tmul b y =>
      have hz := laws hc i j h x y
      simp only [Algebra.TensorProduct.tmul_mul_tmul,out_tmul,hz.1,hz.2.1,hz.2.2,map_add,map_mul]
      refine ⟨?_,fun l => ?_,?_⟩ <;> ring

end Reading

end
end UnitDistance.BinaryTower.Presentation.Cycling
