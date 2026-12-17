module

public import UnitDistance.Ihara.Eight.Raw.Fold
public import UnitDistance.Ihara.Eight.Raw.Labels
public import UnitDistance.Ihara.Eight.Data
public import UnitDistance.Ihara.Ranks.HighColumns

@[expose] public section

/-! Every projected equation through length eight is zero or a
translate of one of the five reversed Taylor templates. The statement
uses the whole defining set, including the truncation ideal. -/

namespace UnitDistance.Ihara.Eight.Raw
open UnitDistance.BinaryTower.Presentation
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

variable {C : High.Cut} {N r : ℕ} {p : Free (Fin 8)}

theorem relation_of_cut (hc : 191*C.b ≤ 64*C.a) (hN : 8 ≤ N) (n : ℕ)
    (hp : p ∈ Three.constraints 6 C N (2^r)) :
    eval (turn n) p ∈ level X 9 ∨ ∃ s < 7, ∃ j < 5,
      eval (turn n) p - ((folded s j).map (word X)).sum ∈ level X 9 := by
  obtain ⟨q,hq,rfl⟩ := hp
  rcases hq with hu | ⟨s,j,m,ha,rfl⟩
  · exact Or.inl (free_filtered.eval_mem (turn_mem n)
      (Three.rev_level (down X (by omega : 9 ≤ N+1) hu)))
  rcases classify hc ha with rfl | hw
  · have h := expand (r:=r) (s:=s) (j:=j) hN n
    by_cases hj : j < 5
    · exact Or.inr ⟨_,Nat.mod_lt _ (by decide : 0 < 7),j,hj,h⟩
    rw [folded_nil _ (Nat.le_of_not_gt hj),List.map_nil,List.sum_nil,sub_zero] at h
    exact Or.inl h
  exact Or.inl (free_filtered.eval_mem (turn_mem n)
    (Three.rev_level (down X hw (High.equation_mem 6 r s ha))))

theorem relation (hN : 8 ≤ N) (n : ℕ)
    (hp : p ∈ Three.constraints 6 Eight.cut N (2^r)) :
    eval (turn n) p ∈ level X 9 ∨ ∃ s < 7, ∃ j < 5,
      eval (turn n) p - ((folded s j).map (word X)).sum ∈ level X 9 :=
  relation_of_cut (C:=Eight.cut) (by decide +kernel) hN n hp

end
end UnitDistance.Ihara.Eight.Raw
