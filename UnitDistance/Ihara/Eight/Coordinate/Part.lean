module

public import UnitDistance.Ihara.Eight.Coordinate.Test
public import UnitDistance.BinaryTower.FinitePresentation

@[expose] public section

/-! Recovering a weighted signature from its finite set of context tests. -/

namespace UnitDistance.Ihara.Eight.Coordinate
open UnitDistance.BinaryTower.Presentation (k word X coefficient read_word)
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

variable {W F : List (List ℕ)} {d : ℕ}

theorem split_iff (a u b w : List ℕ) :
    (a.length + b.length ≤ w.length ∧ w.take a.length = a ∧ w.drop (w.length-b.length) = b) ∧
      (w.drop a.length).take (w.length-(a.length+b.length)) = u ↔ w = a ++ u ++ b := by
  constructor
  · rintro ⟨⟨h,h₁,h₂⟩,h₃⟩
    have h₄ : (w.drop a.length).drop (w.length-(a.length+b.length)) = b := by
      rw [List.drop_drop,show a.length+(w.length-(a.length+b.length)) =
        w.length-b.length by omega,h₂]
    have hu := List.take_append_drop (w.length-(a.length+b.length)) (w.drop a.length)
    rw [h₃,h₄] at hu
    have hs := List.take_append_drop a.length w
    rw [h₁] at hs
    rw [List.append_assoc,hu,hs]
  · rintro rfl
    have hl : (a++u++b).length-b.length = (a++u).length := by
      simp only [List.length_append]
      omega
    have hm : (a++u++b).length-(a.length+b.length) = u.length := by
      simp only [List.length_append]
      omega
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · simp only [List.length_append]
      omega
    · simp [List.append_assoc]
    · rw [hl]; simp
    · rw [hm,List.append_assoc]; simp

theorem part_cons (F : List (List ℕ)) (a u b w : List ℕ) :
    part (u :: F) a b w = (if w = a ++ u ++ b then 1 else 0) + part F a b w := by
  unfold part
  by_cases hv : w = a ++ u ++ b
  · obtain ⟨h,h'⟩ := (split_iff a u b w).mpr hv
    rw [ite_eq_left h,ite_eq_left hv,ite_eq_left h,h']
    simp [Nat.add_comm]
  rw [ite_eq_right hv,zero_add]
  split
  · rename_i h
    have hh : (w.drop a.length).take (w.length-(a.length+b.length)) ≠ u :=
      fun he => hv ((split_iff a u b w).mp ⟨h,he⟩)
    simp [Ne.symm hh]
  · rfl

theorem part_zero (a b w : List ℕ) (h : ∀ u ∈ F, w ≠ a ++ u ++ b) :
    part F a b w = 0 := by
  induction F with
  | nil => simp [part]
  | cons u F ih =>
    rw [part_cons,ite_eq_right (h u (by simp)),zero_add]
    exact ih (fun t ht => h t (List.mem_cons_of_mem _ ht))

theorem cancel.all (hc : cancel W F d) (hlen : ∀ w ∈ W, w.length = d)
    (hF : ∀ u ∈ F, 4 ≤ u.length) (a b : List ℕ) :
    (W.map (part F a b)).sum % 2 = 0 := by
  by_cases h : ∃ w ∈ W, ∃ u ∈ F, w = a ++ u ++ b
  · obtain ⟨w,hw,u,hu,he⟩ := h
    have hh := hlen w hw
    have ht := hF u hu
    have hl := congrArg List.length he
    simp only [List.length_append] at hl
    have hm := hc w hw a.length (List.mem_range.mpr (by omega))
      b.length (List.mem_range.mpr (by omega))
    obtain ⟨⟨_,ha,hb⟩,_⟩ := (split_iff a u b w).mpr he
    rwa [ha,← hh,hb] at hm
  have hz : ∀ w ∈ W, part F a b w = 0 :=
    fun w hw => part_zero a b w (fun u hu he => h ⟨w,hw,u,hu,he⟩)
  have hmap : W.map (part F a b) = W.map (fun _ => (0 : ℕ)) :=
    List.map_congr_left hz
  rw [hmap]
  simp

theorem coefficient_part (F : List (List ℕ)) (a b w : List ℕ) :
    coefficient w (word X a * (F.map (word X)).sum * word X b) = (part F a b w : k) := by
  induction F with
  | nil => simp [part]
  | cons u F ih =>
    rw [List.map_cons,List.sum_cons,mul_add,add_mul,map_add,
      ← UnitDistance.BinaryTower.Presentation.append,
      ← UnitDistance.BinaryTower.Presentation.append,read_word,ih,part_cons,Nat.cast_add]
    split <;> simp

end
end UnitDistance.Ihara.Eight.Coordinate
