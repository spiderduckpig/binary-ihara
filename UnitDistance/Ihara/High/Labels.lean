module

public import UnitDistance.Ihara.High.Period

@[expose] public section

/-!
# Finite labels for the two degree-four sites

The three candidates are inspected in increasing order at each index.
Several admissible odd numerators can have the same index.
-/

namespace UnitDistance.Ihara.High
open Profile
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def labelList (C : Cut) (L : ℕ) : List (ℕ × ℕ) :=
  (List.range (limit C L)).flatMap fun j =>
    (List.range 3).filterMap fun d =>
      let m := candidate C j d
      if label C L j m then some (j,m) else none

def labels (C : Cut) (L : ℕ) : Finset (ℕ × ℕ) := (labelList C L).toFinset

variable {C : Cut} {L M j m : ℕ}

theorem mem_labels_cutoff : (j,m) ∈ labels C L ↔ j < limit C L ∧ label C L j m := by
  simp only [labels, List.mem_toFinset, labelList, List.mem_flatMap, List.mem_range,
    List.mem_filterMap]
  constructor
  · rintro ⟨a,ha,d,_,he⟩
    split at he
    next h =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
      exact ⟨ha,h⟩
    next => contradiction
  · rintro ⟨hj,h⟩
    obtain ⟨d,hd,rfl⟩ := candidate_exists (entry_of_label h)
    exact ⟨j,hj,d,hd,if_pos h⟩

theorem mem_labels (hc : C = cutA ∨ C = cutB) :
    (j,m) ∈ labels C L ↔ label C L j m := by
  rw [mem_labels_cutoff]
  exact and_iff_right_of_imp (label_bound hc)

theorem mem_labels_iff {x : ℕ × ℕ} (hc : C = cutA ∨ C = cutB) :
    x ∈ labels C L ↔ label C L x.1 x.2 := mem_labels hc

theorem labels_mono (hle : L ≤ M) : labels C L ⊆ labels C M := by
  rintro ⟨j,m⟩ h
  obtain ⟨hj,hm⟩ := mem_labels_cutoff.mp h
  refine mem_labels_cutoff.mpr ⟨hj.trans_le ?_, label_mono hle hm⟩
  unfold limit
  exact Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.div_le_div_right hle) _)) _

theorem even_mem (C : Cut) (L : ℕ) : (0,4) ∈ labels C L :=
  mem_labels_cutoff.mpr ⟨by unfold limit; omega, even C L⟩

theorem labelListA_seven : labelList cutA 7 =
    [(0,4),(1,5),(1,7),(2,11),(3,21),(4,41),(5,79),(5,81),(6,159),
      (7,317),(8,633),(9,1265)] := by decide +kernel

theorem labelListB_seven : labelList cutB 7 =
    [(0,4),(1,7),(2,11),(2,13),(3,23),(4,43),(4,45),(5,87),(6,171),
      (6,173),(7,343),(8,683),(8,685)] := by decide +kernel

end UnitDistance.Ihara.High
