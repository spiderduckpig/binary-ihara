module

public import UnitDistance.Ihara.Eight.Rows
public import UnitDistance.Ihara.Ranks.Raw
public import UnitDistance.BinaryTower.Scale

@[expose] public section

/-!
# Derivatives on independent Taylor letters

Take the last-letter derivative before identifying letters in the cyclic
orbit. Scaling a top and its weight together acts, up to a controlled
filtration error, by translating the free letters. At finite precision
the derivative is therefore an exact translation with a zero prefix.
-/
namespace UnitDistance.Ihara.Eight
open Three Three.Operators
open UnitDistance.BinaryTower.Presentation
open UnitDistance.BinaryTower.Slope (qc_value)
open UnitDistance.BinaryTower.Slope.Weights (shiftLetters)
open MulOpposite
open Finset (sum_congr)

set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section

variable {K B : Type} [Field K] [Ring B] [Algebra K B] [Algebra (ZMod 2) B]
    {F : Flag K B} {d L r v : ℕ} {y : ℕ → B}

local instance charWide : CharP (Free ℕ) 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) (Free ℕ)).injective 2

private theorem wide_filtered : Ranks.Filtered (level (X : ℕ → Free ℕ)) :=
  ⟨down X,all_words _,fun ha hb => mul ha hb⟩

private theorem q_mem {a : ℕ} (ha : 0 < a) (v : ℕ) :
    q (X : ℕ → Free ℕ) a v ∈ level X 1 := by
  rw [q,P,qc_value _ ha]
  exact (opp_weights wide_filtered (letter X)).aug _ _

theorem wide_weight (hf : Ranks.Filtered F) (hy : ∀ j, y j ∈ F 1) (i v : ℕ) :
    wideD y i v ∈ Ranks.W F (High.weight i v - 1) := by
  refine Ranks.mem_W.mpr (fun j => ?_)
  by_cases h : 0 < High.weight i v
  · exact hf.D_mem hy (down X (by omega : High.weight i v - 1 + 1 ≤ High.weight i v)
      (q_weight wide_filtered (letter X) (i:=i) le_rfl v)) j
  rw [show High.weight i v - 1 = 0 by omega]
  exact hf.any _

section Evaluation
variable [CharP B 2]

theorem wide_eval (y : ℕ → B) (a v : ℕ) : eval y (q X a v) = q y a v := by
  let f := (eval y).toRingHom.op
  have h : f ∘ (fun i : ℕ => op (X i)) = fun i => op (y i) := by
    funext i
    exact congrArg op (eval_X y i)
  have he := map_value f (fun i : ℕ => op (X i)) a v
  rw [h] at he
  exact congrArg unop he

private theorem wide_eval_entry (y : ℕ → B) (a v u : ℕ) :
    eval y (entry X a v u) = entry y a v u := by
  simp only [entry,map_sum,apply_ite (eval y),wide_eval,map_zero]

private theorem wide_DT (y : ℕ → B) (a i : ℕ) :
    (fun n => Ranks.D y (T X a (q X (2^i)) n)) = T y a (wideD y i) := by
  funext n j
  simp only [T_apply_mul,map_sum,T_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine sum_congr rfl (fun u _ => ?_)
  rw [Ranks.D_product _ _ (q_mem (a:=2^i) (by positivity) u),wide_eval_entry]
  rfl

theorem wide_laws {x : Fin (d+2) → B} (hf : Ranks.Filtered F)
    (hx : ∀ i, x i ∈ F 1)
    (h0 : ∀ p ∈ constraints d cut L (2^r), eval x p = 0) :
    Laws F (revOrbit r x) (wideD (revOrbit r x)) (High.slack cut (L+2) L L) where
  letter := revOrbit_mem r x hf hx
  pole := fun _ v _ hu => entry_pole h0 hu v
  weight := wide_weight hf (revOrbit_mem r x hf hx)
  odd := by
    intro i m hm ho
    rw [wideD,q_odd _ i hm ho,map_zero]
  idem := by
    intro i
    rw [← wide_DT,T_q_idem]
    rfl
  comm := by
    intro i j
    rw [← wide_DT,← wide_DT,T_q_comm]

end Evaluation

/-- Simultaneous scaling of order and weight translates the independent
letters modulo two levels beyond the divisibility of the weight. -/
theorem q_shift_free (hv : 2^L ∣ v) (h i : ℕ) :
    q (X : ℕ → Free ℕ) (2^(h+i)) (2^h * v) -
      q (fun j => X (h+j)) (2^i) v ∈ level X (L+2) := by
  by_cases hp : 0 < v
  · have hs := (opp_weights wide_filtered (letter X)).scale_many hp hv (2^i) h
    have he : shiftLetters (fun j : ℕ => op (X j)) h = fun j => op (X (h+j)) := by
      funext j
      rw [shiftLetters,Nat.add_comm]
    rw [he] at hs
    rw [q,P,q,P,pow_add,qc_value _ (by positivity),qc_value _ (by positivity)]
    exact hs
  rw [show v = 0 by omega,Nat.mul_zero,q_zero _ (by positivity),q_zero _ (by positivity),
    sub_self]
  exact Submodule.zero_mem _

/-- Translating the alphabet adds a zero prefix to the derivative, evaluated
on the corresponding tail of the original letters. -/
private theorem D_shift (y : ℕ → B) (h j : ℕ) (p : Free ℕ) :
    Ranks.D y (eval (fun n => X (h+n)) p) j =
      if j < h then 0 else Ranks.D (fun n => y (h+n)) p (j-h) := by
  have hp : p ∈ level X 0 := by rw [all_words]; trivial
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨l,_,rfl⟩ := hp
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l i _ =>
      rw [append,cons,nil,mul_one,map_mul,eval_X,Ranks.D_final,Ranks.D_final,
        eval_word,eval_word,map_word]
      have he : eval y ∘ (fun n => X (h+n)) = fun n => y (h+n) :=
        funext (fun n => eval_X _ _)
      rw [he]
      by_cases hj : j < h
      · rw [ite_eq_left hj,ite_eq_right (by omega : j ≠ h+i)]
      simp only [ite_eq_right hj,show j = h+i ↔ j-h = i by omega]
  | zero => simp
  | add a b _ _ ha hb => by_cases hj : j < h <;> simp [hj,ha,hb]
  | smul c a _ ha => by_cases hj : j < h <;> simp [hj,ha]

theorem wideD_shift_apply (hf : Ranks.Filtered F) (hl : F L = ⊥)
    (hy : ∀ j, y j ∈ F 1) (hv : 2^L ∣ v) (h i j : ℕ) :
    wideD y (h+i) (2^h * v) j =
      if j < h then 0 else wideD (fun n => y (h+n)) i v (j-h) := by
  rw [wideD,hf.D_eq hl hy (down X (Nat.le_succ (L+1)) (q_shift_free hv h i)),
    ← wide_eval (fun n => X (h+n)),D_shift]
  rfl

theorem wideD_before (hf : Ranks.Filtered F) (hl : F L = ⊥)
    (hy : ∀ j, y j ∈ F 1) (hv : 2^L ∣ v) (h i : ℕ) {j : ℕ} (hj : j < h) :
    wideD y (h+i) (2^h * v) j = 0 := by
  rw [wideD_shift_apply hf hl hy hv,ite_eq_left hj]

theorem wideD_after (hf : Ranks.Filtered F) (hl : F L = ⊥)
    (hy : ∀ j, y j ∈ F 1) (hv : 2^L ∣ v) (h i j : ℕ) :
    wideD y (h+i) (2^h * v) (h+j) = wideD (fun n => y (h+n)) i v j := by
  rw [wideD_shift_apply hf hl hy hv,ite_eq_right (by omega : ¬ h+j < h),Nat.add_sub_cancel_left]

end
end UnitDistance.Ihara.Eight
