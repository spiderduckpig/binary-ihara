module

public import UnitDistance.Ihara.IndexCurve

@[expose] public section

/-!
# An affine function with simple poles in a prescribed set

Take one nonzero principal part at each selected place. If there are
more places than the dimension of the obstruction space, a nonzero
binary combination comes from a global affine function.
-/

namespace UnitDistance.Ihara.Index.SimplePoles

open Curve Module
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K I : Type} [Field K]

theorem bit (c : F) : c = 0 ∨ c = 1 :=
  (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide +kernel) c

variable (P : I → Place K) (u : ∀ i, (P i).L)

/-- One principal-part coefficient per element of a finite set. -/
def columns (s : Finset I) : (s → F) →ₗ[F] Place.Space P where
  toFun a i := if hi : i ∈ s then a ⟨i,hi⟩ • (P i).part (u i) else 0
  map_add' a b := by
    funext i
    by_cases hi : i ∈ s <;> simp [hi,add_smul]
  map_smul' c a := by
    funext i
    by_cases hi : i ∈ s <;> simp [hi,smul_smul]

variable [Algebra F K]

/-- The only possible poles are in `s`, with order controlled by `u`.
The last condition excludes both binary constants. -/
structure Supported (t : K) (s : Finset I) (x : K) : Prop where
  affine_mem : x ∈ affine t
  pole : ∀ i ∈ s, (P i).ν ((P i).loc x) ≤ (P i).ν (u i)
  regular : ∀ i ∉ s, (P i).ν ((P i).loc x) ≤ 1
  nonzero : x^2-x ≠ 0

variable {P u} {s : Finset I} (hu : ∀ i ∈ s, 1 < (P i).ν (u i))

include hu in
theorem columns_injective : Function.Injective (columns P u s) := by
  intro a b hab
  funext i
  have hi := congrFun hab i.val
  simp only [columns,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_left i.property] at hi
  have hn : (P i.val).part (u i.val) ≠ 0 :=
    fun h => (hu _ i.property).not_ge (((P i.val).part_zero _).mp h)
  exact smul_left_injective F hn hi

include hu in
theorem exists_supported {t : K}
    [FiniteDimensional F (Place.Space P ⧸ (affine t).map (Place.read P))]
    (hs : finrank F (Place.Space P ⧸ (affine t).map (Place.read P)) < s.card) :
    ∃ x, Supported P u t s x := by
  let D := ((affine t).map (Place.read P)).mkQ.comp (columns P u s)
  have hD : D.ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rwa [finrank_pi,Fintype.card_coe]
  obtain ⟨a,ha,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD
  have ha' : columns P u s a ∈ (affine t).map (Place.read P) :=
    (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp ha)
  obtain ⟨x,hx,he⟩ := ha'
  have hn : Place.read P x ≠ 0 := by
    intro h
    exact hne (columns_injective hu (he.symm.trans (h.trans (map_zero _).symm)))
  refine ⟨x,hx,?_,?_,?_⟩
  · intro i hi
    have h := congrFun he i
    simp only [Place.read_apply,columns,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_left hi] at h
    rcases bit (a ⟨i,hi⟩) with hbit|hbit
    · rw [hbit,zero_smul] at h
      exact (((P i).part_zero _).mp h).trans (hu i hi).le
    · rw [hbit,one_smul] at h
      have hv := (((P i).part_eq _ _).mp h).trans (hu i hi).le
      simpa only [sub_add_cancel] using (P i).ν.map_add_le hv (le_refl ((P i).ν (u i)))
  · intro i hi
    apply ((P i).part_zero _).mp
    have h := congrFun he i
    simpa only [Place.read_apply,columns,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_right hi] using h
  · have h0 : x ≠ 0 := fun h => hn (h.symm ▸ map_zero (Place.read P))
    have h1 : x ≠ 1 := by
      intro h
      apply hn
      rw [h,Place.read_zero]
      intro i
      rw [map_one,map_one]
    rw [sq,← mul_sub_one]
    exact mul_ne_zero h0 (sub_ne_zero.mpr h1)

end
end UnitDistance.Ihara.Index.SimplePoles
