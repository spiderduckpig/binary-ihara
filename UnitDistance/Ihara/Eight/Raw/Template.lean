module

public import UnitDistance.Ihara.Eight.Raw.Match
public import UnitDistance.Ihara.Eight.Raw.Memo
public import UnitDistance.Ihara.Nine.Identities.Accuracy
public import UnitDistance.Ihara.Three.RawOrder

@[expose] public section

/-! At every precision at least eight the Taylor coefficients have
the same templates through length eight, with the top index shifted.
The formulas here still use the original order of multiplication. -/

namespace UnitDistance.Ihara.Eight.Raw
open UnitDistance.BinaryTower
open Presentation (word)
open Trace.Raw Trace.Raw.Code Slope Slope.Weights
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
noncomputable section

variable {A : Type} [Ring A] [CharP A 2] {W : ℕ → AddSubgroup A} {x : ℕ → A}
    {N j : ℕ}

theorem template (g : Weights W x) (hN : 8 ≤ N) (j : ℕ) :
    atScale x N j (Three.num j) -
      ((words j).map (fun w => word (fun t => x (N+j-t)) w.reverse)).sum ∈ W 9 := by
  by_cases hj : 5 ≤ j
  · rw [words_nil hj,List.map_nil,List.sum_nil,sub_zero]
    exact g.anti (by omega : 9 ≤ j+4) (Three.scale_depth g 0 N j)
  obtain ⟨hb,p,hp,hw,hi⟩ := matched (Nat.lt_of_not_ge hj)
  have h₀ : 0 < 2^8 * Three.num j := by unfold Three.num; positivity
  let y := shiftLetters x (N-8)
  have he : ((words j).map (fun w => word (fun t => x (N+j-t)) w.reverse)).sum =
      evaluate y p := by
    rw [← hw,List.map_map,evaluate]
    apply congrArg List.sum
    apply List.map_congr_left
    intro w h
    simp only [Function.comp_apply,dist,List.reverse_reverse,word,Code.read,List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro i hh
    have := hi w h i hh
    dsimp only [Function.comp_apply,y,shiftLetters]
    exact congrArg x (by omega)
  have hc := (Nine.Identities.Fast.accurate (g.shifted (N-8)) correct _ _ _ _ _
    (Nat.lt_succ_self _) h₀ hb (show memo.get (2^(8+j)) (2^8*Three.num j) 8 = some p from hp)).correct
  have ha : 1 < 2^(8+j) := Nat.one_lt_two_pow (by omega)
  rw [Nine.Identities.Fast.target,ite_eq_right (by omega),ite_eq_right (by omega),
    qc_value _ (by omega)] at hc
  have hs := g.scale_many h₀ (dvd_mul_right (2^8) (Three.num j)) (2^(8+j)) (N-8)
  rw [← mul_assoc,← pow_add,show N-8+(8+j) = N+j by omega,
    ← pow_add,Nat.sub_add_cancel hN] at hs
  rw [he,atScale]
  have ht := (W 9).sub_mem (g.anti (Nat.le_succ 9) hs) hc
  rwa [sub_sub_sub_cancel_right] at ht

end
end UnitDistance.Ihara.Eight.Raw
