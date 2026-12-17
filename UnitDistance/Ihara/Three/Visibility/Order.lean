module

public import UnitDistance.Ihara.Ranks.Dimensions
public import Mathlib.Order.CompleteLattice.Finset
public import Mathlib.Order.WellFoundedSet

@[expose] public section

/-!
# Dimension growth over a finite partially ordered family

Adjoin subspaces in an order extending the given precedence relation.
At each step it suffices to estimate the new dimension modulo the strict
predecessors, even if some of the other subspaces were adjoined already.
-/

namespace UnitDistance.Ihara.Three.Visibility
open Ranks Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {k B ι J : Type} [Field k] [Ring B] [Algebra k B]

def prior (r : J → J → Prop) (Y : J → Submodule k (ι → B)) (i : J) :=
  ⨆ j, ⨆ _ : r j i, Y j

theorem seen_layers [Fintype J] [Fintype ι] [FiniteDimensional k B]
    (F : ℕ → Submodule k B) (n : ℕ) (r : J → J → Prop)
    (hw : WellFounded (fun i j => r j i)) (Y : J → Submodule k (ι → B)) (p : J → ℚ)
    (hp : ∀ i, seen F (prior r Y i ⊔ Y i) n - seen F (prior r Y i) n ≤ p i) :
    seen F (⨆ i, Y i) n ≤ ∑ i, p i := by
  let U (s : Finset J) := ⨆ i ∈ s, Y i
  have aux (s : Finset J) (hs : ∀ i ∈ s, ∀ j, r j i → j ∈ s) :
      seen F (U s) n ≤ ∑ i ∈ s, p i := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases h : s.Nonempty
      · obtain ⟨i,hi,hlast⟩ := hw.has_min (s : Set J) h
        change i ∈ s at hi
        have hprev : prior r Y i ≤ U (s.erase i) := by
          refine iSup₂_le fun j hj => le_iSup₂_of_le j (mem_erase.mpr ⟨?_,hs i hi j hj⟩) le_rfl
          rintro rfl
          exact hlast _ hi hj
        have hsmall : seen F (U (s.erase i)) n ≤ ∑ j ∈ s.erase i, p j := by
          apply ih _ (erase_ssubset hi)
          intro j hj l hl
          have hj' := (mem_erase.mp hj).2
          refine mem_erase.mpr ⟨?_, hs j hj' l hl⟩
          rintro rfl
          exact hlast _ hj' hl
        have hu : U s = U (s.erase i) ⊔ Y i := by
          have he := Finset.iSup_insert i (s.erase i) Y
          rw [insert_erase hi, sup_comm] at he
          exact he
        have hstep := (seen_step (V:=Y i) hprev n).trans (hp i)
        rw [hu, ← add_sum_erase _ p hi]
        linarith only [hstep,hsmall]
      · rw [not_nonempty_iff_eq_empty.mp h]
        simp [U,seen]
  simpa [U] using aux univ (fun _ _ _ _ => mem_univ _)

end
end UnitDistance.Ihara.Three.Visibility
