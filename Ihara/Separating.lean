module

public import Ihara.Trace
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Trace one from separating coordinates

For each nonidentity permutation take a coordinate on which its difference
is a unit. A product of coordinate differences isolates the identity. Expanding
one factor at a time shows that the traces generate the unit ideal after
extension of scalars. Integrality then gives a trace-one element downstairs.
-/

namespace Ihara.Resolution

open Finset
noncomputable section
set_option autoImplicit false

variable {k Γ R O G : Type} [Field k] [Group Γ] [TopologicalSpace Γ]
    [CommRing R] [CommRing O] [Group G] [Fintype G]
    (E : Resolution k Γ R) (π : Γ →* G)

def Covariant (v : G → R) : Prop := ∀ x i, E.act x (v i) = v (π x*i)

def Separates : Prop := ∀ i : G, i ≠ 1 → ∃ v, E.Covariant π v ∧ IsUnit (v i - v 1)

theorem covariant_one : E.Covariant π (fun _ => 1) := fun x _ => map_one (E.act x)

theorem covariant_mul {u v : G → R} (hu : E.Covariant π u) (hv : E.Covariant π v) :
    E.Covariant π (fun i => u i * v i) := by
  intro x i
  rw [map_mul,hu,hv]

variable (j : O →+* R) (hj : ∀ x a, E.act x (j a) = j a)

def traceIdeal (hj : ∀ x a, E.act x (j a) = j a) : Ideal O where
  carrier := {a | ∃ v : G → R, E.Covariant π v ∧ ∑ i, v i = j a}
  zero_mem' := ⟨fun _ => 0,fun x _ => map_zero (E.act x),by simp⟩
  add_mem' := by
    rintro a b ⟨u,hu,he⟩ ⟨v,hv,hf⟩
    refine ⟨fun i => u i + v i,?_,?_⟩
    · intro x i
      rw [map_add,hu,hv]
    · rw [sum_add_distrib,he,hf,map_add]
  smul_mem' := by
    rintro a b ⟨v,hv,he⟩
    refine ⟨fun i => j a * v i,?_,?_⟩
    · intro x i
      rw [map_mul,hj,hv]
    · rw [← mul_sum,he,smul_eq_mul,map_mul]

variable (full : ∀ z, (∀ x, E.act x z = z) → ∃ a, j a = z)

include full in
theorem sum_in_extension {v : G → R} (hv : E.Covariant π v) :
    ∑ i, v i ∈ (E.traceIdeal π j hj).map j := by
  have hs (x : Γ) : E.act x (∑ i, v i) = ∑ i, v i := by
    rw [map_sum]
    exact (sum_congr rfl (fun i _ => hv x i)).trans (sum_left (π x) v)
  obtain ⟨a,ha⟩ := full _ hs
  have hm : a ∈ E.traceIdeal π j hj := ⟨v,hv,ha.symm⟩
  rw [← ha]
  exact Ideal.mem_map_of_mem j hm

include full in
theorem product_in_extension (u : G → G → R) (hu : ∀ g, E.Covariant π (u g))
    (s : Finset G) {v : G → R} (hv : E.Covariant π v) :
    (∑ i, (∏ g ∈ s, (u g g - u g i)) * v i) ∈ (E.traceIdeal π j hj).map j := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty => simpa using E.sum_in_extension π j hj full hv
  | @insert g s hg ih =>
    have he :
        (∑ i, (∏ a ∈ insert g s, (u a a - u a i)) * v i) =
        u g g * (∑ i, (∏ a ∈ s, (u a a - u a i)) * v i) -
          ∑ i, (∏ a ∈ s, (u a a - u a i)) * (u g i * v i) := by
      rw [mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [prod_insert hg]
      ring
    rw [he]
    exact ((E.traceIdeal π j hj).map j).sub_mem (Ideal.mul_mem_left _ _ (ih hv))
      (ih (E.covariant_mul π (hu g) hv))

include full hj in
theorem weights_of_separates (hinj : Function.Injective j) (hint : j.IsIntegral)
    (hs : E.Separates π) : ∃ v, E.Weights π v := by
  classical
  have hx (g : G) : ∃ v, E.Covariant π v ∧ (g ≠ 1 → IsUnit (v g - v 1)) := by
    by_cases he : g = 1
    · exact ⟨_,E.covariant_one π,fun h => (h he).elim⟩
    obtain ⟨v,hv,h⟩ := hs g he
    exact ⟨v,hv,fun _ => h⟩
  choose u hu he using hx
  let s := univ.erase (1 : G)
  have hh := E.product_in_extension π j hj full u hu s (E.covariant_one π)
  have ha : IsUnit (∑ i, (∏ g ∈ s, (u g g - u g i)) * (1:R)) := by
    rw [sum_eq_single_of_mem (1:G) (mem_univ _),mul_one]
    · exact IsUnit.prod_iff.mpr fun g hg => he g (mem_erase.mp hg).1
    · intro i _ hi
      have hm : i ∈ s := mem_erase.mpr ⟨hi,mem_univ _⟩
      rw [prod_eq_zero hm (sub_self _),zero_mul]
  have ht := (Ideal.map_eq_top_iff j hinj hint).mp (Ideal.eq_top_of_isUnit_mem _ hh ha)
  obtain ⟨v,hv,h⟩ := (Ideal.eq_top_iff_one (E.traceIdeal π j hj)).mp ht
  exact ⟨v,h.trans (map_one j),hv⟩

end
end Ihara.Resolution
