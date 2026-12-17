module

public import UnitDistance.Ihara.Three.Presentation

@[expose] public section

/-!
# Reversal of free binary polynomials

Reversing a word exchanges its two ends and preserves its length.
Evaluation of a reversed polynomial is evaluation in the opposite ring
followed by forgetting the opposite multiplication.
-/

namespace UnitDistance.Ihara.Three
open UnitDistance.BinaryTower.Presentation
open MulOpposite
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000

variable {ι : Type} {n : ℕ} {p : Free ι}

@[simp] theorem rev_zero : rev (0 : Free ι) = 0 := by rw [rev,map_zero,unop_zero]

@[simp] theorem rev_one : rev (1 : Free ι) = 1 := by rw [rev,map_one,unop_one]

@[simp] theorem rev_X (i : ι) : rev (X i) = X i := by rw [rev,eval_X,unop_op]

@[simp] theorem rev_add (a b : Free ι) : rev (a+b) = rev a + rev b := by
  simp only [rev,map_add,unop_add]

@[simp] theorem rev_sub (a b : Free ι) : rev (a-b) = rev a - rev b := by
  simp only [rev,map_sub,unop_sub]

@[simp] theorem rev_neg (a : Free ι) : rev (-a) = -rev a := by
  simp only [rev,map_neg,unop_neg]

@[simp] theorem rev_smul (c : k) (a : Free ι) : rev (c • a) = c • rev a := by
  simp only [rev,map_smul,unop_smul]

@[simp] theorem rev_mul (a b : Free ι) : rev (a*b) = rev b * rev a := by
  simp only [rev,map_mul,unop_mul]

@[simp] theorem rev_pow (p : Free ι) (n : ℕ) : rev (p^n) = rev p ^ n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,rev_one]
  | succ n ih => rw [pow_succ,rev_mul,ih,← pow_succ']

@[simp] theorem rev_word (w : List ι) : rev (word X w) = word X w.reverse := by
  induction w with
  | nil => exact rev_one
  | cons i w ih => rw [cons,rev_mul,ih,rev_X,List.reverse_cons,append,cons,nil,mul_one]

@[simp] theorem rev_rev (a : Free ι) : rev (rev a) = a := by
  have h : a ∈ level X 0 := by rw [all_words]; trivial
  induction h using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨w,_,rfl⟩ := ha
    rw [rev_word,rev_word,List.reverse_reverse]
  | zero => rw [rev_zero,rev_zero]
  | add a b _ _ ha hb => rw [rev_add,rev_add,ha,hb]
  | smul c a _ ha => rw [rev_smul,rev_smul,ha]

theorem rev_level (h : p ∈ level X n) : rev p ∈ level X n := by
  induction h using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨w,hw,rfl⟩ := hp
    rw [rev_word]
    exact depth X (by rw [List.length_reverse]; exact hw)
  | zero => rw [rev_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [rev_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [rev_smul]; exact Submodule.smul_mem _ c ha

@[simp] theorem rev_mem_level : rev p ∈ level X n ↔ p ∈ level X n :=
  ⟨fun h => by simpa only [rev_rev] using rev_level h,rev_level⟩

variable {B : Type} [Ring B]

theorem unop_word (x : ι → B) (w : List ι) :
    unop (word (fun i => op (x i)) w) = word x w.reverse := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [cons,unop_mul,ih,unop_op,List.reverse_cons,append,cons,nil,mul_one]

variable [Algebra k B]

theorem eval_rev (x : ι → B) (a : Free ι) :
    eval x (rev a) = unop (eval (fun i => op (x i)) a) := by
  have h : a ∈ level X 0 := by rw [all_words]; trivial
  induction h using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨w,_,rfl⟩ := ha
    rw [rev_word,eval_word,eval_word,unop_word]
  | zero => rw [rev_zero,map_zero,map_zero,unop_zero]
  | add a b _ _ ha hb => rw [rev_add,map_add,map_add,unop_add,ha,hb]
  | smul c a _ ha => rw [rev_smul,map_smul,map_smul,unop_smul,ha]

theorem eval_op (x : ι → B) (a : Free ι) :
    eval (fun i => op (x i)) (rev a) = op (eval x a) := by
  simpa only [rev_rev,op_unop] using (congrArg op (eval_rev x (rev a))).symm

theorem eval_rev_equation (d : ℕ) (x : Fin (d+2) → B) (H L s j m : ℕ) :
    eval x (rev (Cycling.equation d X H L s j m)) =
      unop (Cycling.equation d (fun i => op (x i)) H L s j m) := by
  let f := eval (fun i => op (x i))
  have h : f.toRingHom ∘ X = fun i => op (x i) := funext fun i => eval_X _ i
  rw [eval_rev]
  apply congrArg unop
  exact (Cycling.map_eq d f.toRingHom X s j m).trans (by rw [h])

theorem eval_constraints_iff {d L H : ℕ} {C : High.Cut} (x : Fin (d+2) → B) :
    (∀ p ∈ constraints d C L H, eval x p = 0) ↔
    (∀ p ∈ High.Cycling.constraints d C L H, eval (fun i => op (x i)) p = 0) := by
  constructor
  · intro h p hp
    apply unop_injective
    rw [← eval_rev,h _ ⟨p,hp,rfl⟩,unop_zero]
  · rintro h _ ⟨p,hp,rfl⟩
    rw [eval_rev,h p hp,unop_zero]

end
end UnitDistance.Ihara.Three
