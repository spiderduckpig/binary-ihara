module

public import UnitDistance.Ihara.IntegralPair
public import UnitDistance.Ihara.Separating
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

/-!
# A quadratic Artin–Schreier field with its two coordinates

The field, basis and lifting property are bundled to avoid making
representation choices part of the statement about principal parts.
-/

namespace UnitDistance.Ihara.Six
open Seed Curve Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

structure Quad {K : Type} [Field K] (f : K) where
  L : Type
  [field : Field L]
  [char : CharP L 2]
  [algebra : Algebra K L]
  [finite : FiniteDimensional K L]
  [separable : Algebra.IsSeparable K L]
  y : L
  equation : y^2 + y = algebraMap K L f
  bij : Function.Bijective (Residue.step (algebraMap K L) y)
  extend : ∀ {E : Type} [Field E] (e : K →+* E) (z : E), z^2+z = e f →
    ∃ g : L →+* E, (∀ x, g (algebraMap K L x) = e x) ∧ g y = z

attribute [instance] Quad.field Quad.char Quad.algebra Quad.finite Quad.separable

namespace Quad
variable {K : Type} [Field K] {f : K} (u : Quad f)

abbrev ι := algebraMap K u.L
abbrev row := Residue.step u.ι u.y

theorem pair (a b : K) : u.row (a,b) = u.ι a + u.ι b*u.y := rfl

theorem represent (z : u.L) : ∃ a b : K, u.ι a + u.ι b*u.y = z := by
  obtain ⟨⟨a,b⟩,h⟩ := u.bij.2 z
  exact ⟨a,b,h⟩

section Construction
theorem basis_inj {E : Type} [Field E] (e : K →+* E)
    (h : ∀ r, r^2+r ≠ f) {z : E} (hz : z^2+z = e f) :
    Function.Injective (Residue.step e z) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  change e a + e b * z = e c + e d * z at he
  have hb : b = d := by
    by_contra hn
    have he' : e ((c-a)/(b-d)) = z := by
      rw [map_div₀,map_sub,map_sub,div_eq_iff (sub_ne_zero.mpr (e.injective.ne hn))]
      linear_combination -he
    exact h ((c-a)/(b-d)) (e.injective (by rw [map_add,map_pow,he',hz]))
  rw [hb] at he
  exact Prod.ext (e.injective (add_right_cancel he)) hb

def poly (f : K) : K[X] := X^2+X-C f

theorem degree (f : K) : (poly f).natDegree = 2 := by
  unfold poly
  compute_degree!

theorem irr (h : ∀ r, r^2+r ≠ f) : Irreducible (poly f) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [degree]; decide
  · intro x
    simpa [IsRoot,poly,sub_eq_zero] using h x

variable [CharP K 2]

theorem sep (f : K) : (poly f).Separable := by
  have hd : derivative (X^2 : K[X]) = 0 := by
    rw [pow_two,derivative_mul,mul_comm]
    exact Code.twice _
  rw [separable_def',poly,derivative_sub,derivative_add,hd,derivative_X,
    derivative_C,sub_zero,zero_add]
  exact isCoprime_one_right

theorem exists_of_no_root (h : ∀ r, r^2+r ≠ f) : Nonempty (Quad f) := by
  let p := poly f
  let : Fact (Irreducible p) := ⟨irr h⟩
  let L := AdjoinRoot p
  let y := AdjoinRoot.root p
  let e := algebraMap K L
  let : CharP L 2 := charP_of_injective_algebraMap e.injective 2
  have hy : y^2 + y = e f := by
    have he : p.eval₂ e y = 0 := AdjoinRoot.eval₂_root p
    simp [p,poly,sub_eq_zero] at he
    exact he
  let A := (⊥ : Subalgebra K L)
  have hA : y^2+y ∈ A := by rw [hy]; exact A.algebraMap_mem _
  have hr : Set.range (Residue.step e y) = (Set.univ : Set L) := by
    have hh : Set.range e = A := rfl
    rw [Residue.range_step A hh y hA]
    have ht : Algebra.adjoin K ({y} : Set L) ≤ Residue.extend A y hA :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr (Residue.gen_mem _ _ _))
    rw [show Algebra.adjoin K ({y} : Set L) = ⊤ from AdjoinRoot.adjoinRoot_eq_top] at ht
    rw [top_unique ht]
    rfl
  let : FiniteDimensional K L := (AdjoinRoot.powerBasis (irr h).ne_zero).finite
  have sy : IsSeparable K y := (sep f).of_dvd (minpoly.dvd K y (AdjoinRoot.eval₂_root p))
  have hs : Algebra.IsSeparable K L := by
    have ht : Algebra.adjoin K ({y} : Set L) ≤ (separableClosure K L).toSubalgebra :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr (mem_separableClosure_iff.mpr sy))
    rw [show Algebra.adjoin K ({y} : Set L) = ⊤ from AdjoinRoot.adjoinRoot_eq_top] at ht
    exact ⟨fun x => mem_separableClosure_iff.mp (ht Algebra.mem_top)⟩
  refine ⟨⟨L,y,hy,⟨basis_inj e h hy,Set.range_eq_univ.mp hr⟩,?_⟩⟩
  intro E _ g z hz
  have he : p.eval₂ g z = 0 := by simp [p,poly,hz]
  exact ⟨AdjoinRoot.lift g z he,fun _ => AdjoinRoot.lift_of he,AdjoinRoot.lift_root he⟩

end Construction

end Quad

end
end UnitDistance.Ihara.Six
