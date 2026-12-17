module

public import UnitDistance.Ihara.Eight.Raw.Data
public import UnitDistance.BinaryTower.WordPowers

@[expose] public section

/-! Letters in a template count steps below its top weight. The
finite projection kills the last generator and chooses the residue
of the other letters relative to the chosen frame. -/

namespace UnitDistance.Ihara.Eight.Raw
open UnitDistance.BinaryTower.Presentation
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 8000000

noncomputable def turn (n : ℕ) (i : Fin 8) : Free ℕ :=
  if i.val < 7 then X ((n+6*i.val)%7) else 0

theorem turn_mem (n : ℕ) (i : Fin 8) : turn n i ∈ level X 1 := by
  unfold turn
  split
  · exact letter _ _
  exact Submodule.zero_mem _

theorem words_nil {j : ℕ} (hj : 5 ≤ j) : words j = [] := by
  obtain ⟨k,rfl⟩ : ∃ k, j = k + 5 := ⟨j-5,by omega⟩
  rfl

theorem folded_nil (s : ℕ) {j : ℕ} (hj : 5 ≤ j) : folded s j = [] := by
  rw [folded,words_nil hj,List.map_nil]

private theorem sizes :
    ∀ j ∈ List.range 5, ∀ w ∈ words j, j+4 ≤ w.length ∧ w.length ≤ 8 := by
  decide +kernel

theorem length_folded {s j : ℕ} {w : List ℕ} (hw : w ∈ folded s j) :
    j+4 ≤ w.length ∧ w.length ≤ 8 := by
  by_cases hj : 5 ≤ j
  · rw [folded_nil _ hj] at hw
    exact False.elim (List.not_mem_nil hw)
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  rw [List.length_map]
  exact sizes j (List.mem_range.mpr (by omega)) v hv

end UnitDistance.Ihara.Eight.Raw
