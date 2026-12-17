module

public import UnitDistance.Ihara.Eight.Raw.Template
public import UnitDistance.Ihara.Three.OperatorsEval

@[expose] public section

/-!
# Reversed equations in the seven-letter frame

After the last generator maps to zero, the clock is one and every
translate is a residue letter. Reversal puts the words into the same
order as the coefficient functionals.
-/

namespace UnitDistance.Ihara.Eight.Raw
open UnitDistance.BinaryTower Presentation
open Presentation.Cycling (clock orbit idx equation)
open Three.Operators (opp_weights)
open MulOpposite
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
noncomputable section

variable {K B : Type} [Field K] [Ring B] [Algebra K B] [Algebra (ZMod 2) B]
    {F : ℕ → Submodule K B} {x : Fin 8 → B} {N s j r n : ℕ}

omit [Algebra (ZMod 2) B] in
private theorem reverse_sum (z : ℕ → B) (ws : List (List ℕ)) :
    unop ((ws.map fun w => word (fun t => op (z t)) w.reverse).sum) =
      (ws.map (word z)).sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.map_cons,List.sum_cons,unop_add,Three.unop_word,List.reverse_reverse,
      ih,List.map_cons,List.sum_cons]

private theorem distance {w : List ℕ} (hw : w ∈ words j) {t : ℕ} (ht : t ∈ w) :
    t ≤ 8+j := by
  by_cases hj : 5 ≤ j
  · rw [words_nil hj] at hw
    exact False.elim (List.not_mem_nil hw)
  obtain ⟨_,p,_,he,_⟩ := matched (Nat.lt_of_not_ge hj)
  rw [← he] at hw
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hw
  rw [dist,List.mem_reverse] at ht
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  exact Nat.sub_le _ _

theorem expand_at [CharP B 2] (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1)
    (hclock : x (Fin.last 7) = 0) (hN : 8 ≤ N) (s j r : ℕ) :
    eval x (Three.rev (equation 6 X (2^r) N s j (Three.num j))) -
      ((words j).map (word fun t => x (idx 6 (N+j-t+s)))).sum ∈ F 9 := by
  have horb : orbit (2^r) (fun i => op (x i)) = (fun i => op (x (idx 6 i))) := by
    funext i
    change x (7 : Fin 8) = 0 at hclock
    simp [orbit,clock,hclock]
  rw [Three.eval_rev_equation,equation,horb]
  let z := fun i => x (idx 6 i)
  have g := opp_weights hf (x:=z) (fun _ => hx _)
  have ht := template (g.shifted s) hN j
  let u := fun t => x (idx 6 (N+j-t+s))
  change unop (Slope.atScale (Slope.Weights.shiftLetters (fun i => op (z i)) s) N j
    (Three.num j) - ((words j).map fun w => word (fun t => op (u t)) w.reverse).sum) ∈ F 9 at ht
  rw [unop_sub,reverse_sum] at ht
  exact ht

theorem expand_folded [CharP B 2] (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1)
    (hclock : x (Fin.last 7) = 0) (hN : 8 ≤ N) {y : ℕ → B}
    (hy : ∀ u, x (idx 6 u) = y ((n+6*u)%7)) (s j r : ℕ) :
    eval x (Three.rev (equation 6 X (2^r) N s j (Three.num j))) -
      ((folded ((n+6*(s+N+j))%7) j).map (word y)).sum ∈ F 9 := by
  have he : ((folded ((n+6*(s+N+j))%7) j).map (word y)).sum =
      ((words j).map (word fun t => x (idx 6 (N+j-t+s)))).sum := by
    rw [folded,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro w hw
    rw [Function.comp_apply,word,word,List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro t ht
    have := distance hw ht
    rw [Function.comp_apply,hy]
    exact congrArg y (by omega)
  rw [he]
  exact expand_at hf hx hclock hN s j r

theorem free_filtered : Ranks.Filtered (level (X : ℕ → Free ℕ)) :=
  ⟨down X,all_words _,fun ha hb => mul ha hb⟩

theorem expand (hN : 8 ≤ N) (n : ℕ) :
    eval (turn n) (Three.rev (equation 6 X (2^r) N s j (Three.num j))) -
      ((folded ((n+6*(s+N+j))%7) j).map (word X)).sum ∈ level X 9 := by
  let _ : CharP (Free ℕ) 2 :=
    charP_of_injective_algebraMap (algebraMap k (Free ℕ)).injective 2
  refine expand_folded free_filtered (turn_mem n) ?_ hN ?_ s j r
  · rw [turn,ite_eq_right (by decide)]
  intro u
  rw [turn,ite_eq_left (by exact Nat.mod_lt _ (by decide))]
  apply congrArg X
  unfold idx
  simp only
  omega

end
end UnitDistance.Ihara.Eight.Raw
