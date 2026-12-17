module

public import Ihara.LaurentInertia
public import Ihara.TraceBound

@[expose] public section

/-!
# From inertia displacements to trace bounds

Use the uniformizer for all automorphisms in inertia. Outside inertia
there is an integral element with a different residue and hence a
separator of order zero.
-/

namespace Ihara.Ram
noncomputable section
set_option autoImplicit false
open LaurentSeries OrderFn Finset
open scoped Classical

variable (k L : Type) [Field k] [Field L] [Algebra k⸨X⸩ L] [FiniteDimensional k⸨X⸩ L]
    [IsGalois k⸨X⸩ L]

theorem outside_separator (g : Gal(L/k⸨X⸩)) (hg : g ∉ inertia k L) :
    ∃ x : L, (order k L).AtLeast 0 x ∧ x ≠ g x ∧ (order k L).v (x-g x) = 0 := by
  change ¬ ∀ x : L, (order k L).AtLeast 0 x →
    (order k L).AtLeast (step k L) (g x-x) at hg
  push Not at hg
  obtain ⟨x,hx,h⟩ := hg
  rw [step_iff,not_or,not_lt] at h
  refine ⟨x,hx,(sub_ne_zero.mp h.1).symm,?_⟩
  rw [OrderFn.sub_swap]
  exact le_antisymm h.2 ((order k L).atLeast_zero.mp ((aut_bound k L g hx).sub hx))

variable (p : ℕ) [Fact p.Prime] [CharP k p] [Finite k]

theorem trace_inertia (hG : IsPGroup p Gal(L/k⸨X⸩)) :
    TraceBound k⸨X⸩ (order k L) (inertial k L p hG).different := by
  let A := inertial k L p hG
  let a (g : Gal(L/k⸨X⸩)) :=
    if h : g ∈ inertia k L then A.π else (outside_separator k L g h).choose
  have ha (g : Gal(L/k⸨X⸩)) : (order k L).AtLeast 0 (a g) := by
    unfold a
    split
    · exact Or.inr A.pos.le
    · exact (outside_separator k L _ ‹_›).choose_spec.1
  refine trace_bound_of_separators a ha (fun g => aut_bound k L g (ha g)) ?_ ?_
  · intro g hg
    by_cases hi : g ∈ inertia k L
    · rw [show a g = A.π from dif_pos hi]
      intro he
      have hu : A.σ 1 A.π = A.σ ⟨g,hi⟩ A.π := (A.identity _).trans he
      exact hg (congrArg Subtype.val (A.distinct hu).symm)
    · rw [show a g = (outside_separator k L g hi).choose from dif_neg hi]
      exact (outside_separator k L g hi).choose_spec.2.1
  · exact le_of_eq (sum_congr_set (inertia k L : Set Gal(L/k⸨X⸩))
      (fun g => (order k L).v (a g-g (a g))) A.depth
      (fun g hg => by rw [show a g = A.π from dif_pos hg]; rfl)
      (fun g hg => by
        rw [show a g = (outside_separator k L g hg).choose from dif_neg hg]
        exact (outside_separator k L g hg).choose_spec.2.2))

end
end Ihara.Ram
