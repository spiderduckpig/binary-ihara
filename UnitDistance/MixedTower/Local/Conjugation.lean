module

public import UnitDistance.MixedTower.Local.Descent
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Commutator.Basic

@[expose] public section

/-!
# Conjugation on a normal relative Galois group
-/

noncomputable section
open scoped commutatorElement IsMulCommutative

namespace UnitDistance.MixedTower.Local

section
variable {I G : Type} [Group I] [Group G] (j : I →* G)
    (hj : Function.Injective j) (hn : j.range.Normal)

def conjOn (hj : Function.Injective j) (hn : j.range.Normal) (g : G) : MulAut I :=
  let e := MonoidHom.ofInjective hj
  (e.trans (MulAut.conjNormal g)).trans e.symm

theorem conjOn_spec (g : G) (x : I) :
    j (conjOn j hj hn g x) = g * j x * g⁻¹ :=
  MonoidHom.apply_ofInjective_symm hj _

theorem conjOn_mul (g : G) (x : I) :
    g * j x = j (conjOn j hj hn g x) * g := by
  rw [conjOn_spec, inv_mul_cancel_right]

theorem conjOn_pow (g : G) (x : I) (n : ℕ) :
    j ((conjOn j hj hn g)^[n] x) = g^n * j x * (g^n)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', conjOn_spec, ih, pow_succ', mul_inv_rev]
    simp only [mul_assoc]

theorem conjOn_eight (g : G) (h : g^8 = 1) (x : I) :
    (conjOn j hj hn g)^[8] x = x := by
  apply hj
  rw [conjOn_pow,h,one_mul,inv_one,mul_one]

end

variable (K L E : Type) [Field K] [Field L] [Field E]
  [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]
  [IsGalois K L]

abbrev inc := (AlgEquiv.restrictScalarsHom K : Gal(E/L) →* Gal(E/K))
abbrev res := (AlgEquiv.restrictNormalHom L : Gal(E/K) →* Gal(L/K))

omit [IsGalois K L] in
theorem inc_inj : Function.Injective (inc K L E) := AlgEquiv.restrictScalarsHom_injective K

theorem inc_normal : (inc K L E).range.Normal := by
  rw [inc,restrict_range]
  exact MonoidHom.normal_ker _

def action (g : Gal(E/K)) : MulAut Gal(E/L) :=
  conjOn (inc K L E) (inc_inj K L E) (inc_normal K L E) g

theorem action_spec (g : Gal(E/K)) (x : Gal(E/L)) :
    inc K L E (action K L E g x) = g * inc K L E x * g⁻¹ :=
  conjOn_spec _ _ _ _ _

theorem inc_lift {g : Gal(E/K)} (hg : res K L E g = 1) :
    ∃ x, inc K L E x = g := by
  change g ∈ (inc K L E).range
  rw [inc,restrict_range]
  exact hg

theorem action_eq_of_res [IsAbelianGalois L E] (g f : Gal(E/K))
    (h : res K L E g = res K L E f) : action K L E g = action K L E f := by
  obtain ⟨x,hx⟩ := inc_lift K L E (g := f⁻¹ * g) (by rw [map_mul,map_inv,h,inv_mul_cancel])
  have he : g = f * inc K L E x := by rw [hx,mul_inv_cancel_left]
  apply MulEquiv.ext
  intro y
  apply inc_inj K L E
  rw [action_spec,action_spec,he,mul_inv_rev]
  rw [mul_assoc f, ← map_mul, mul_comm x, map_mul, ← mul_assoc f, ← mul_assoc,
    mul_inv_cancel_right]

variable (T : Type) [Field T] [Algebra K T] [Algebra L T] [Algebra T E]
  [IsScalarTower K L T] [IsScalarTower K T E] [IsScalarTower L T E]
  [IsGalois K T] [IsGalois L T]

omit [IsGalois K L] in
theorem res_inc (x : Gal(E/L)) : res K T E (inc K L E x) =
    inc K L T (res L T E x) := by
  ext a
  apply (algebraMap T E).injective
  exact ((inc K L E x).restrictNormal_commutes T a).trans
    (x.restrictNormal_commutes T a).symm

theorem res_action (g : Gal(E/K)) (x : Gal(E/L)) :
    res L T E (action K L E g x) =
      action K L T (res K T E g) (res L T E x) := by
  apply inc_inj K L T
  rw [← res_inc, action_spec, action_spec, map_mul, map_mul, map_inv, res_inc]

theorem action_eq (g : Gal(E/K)) (x : Gal(E/L)) (a : E) :
    action K L E g x a = g (x (g⁻¹ a)) :=
  DFunLike.congr_fun (action_spec K L E g x) a

end UnitDistance.MixedTower.Local

