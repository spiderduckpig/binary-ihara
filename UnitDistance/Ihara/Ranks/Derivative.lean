module

public import UnitDistance.Ihara.Ranks.Basic
public import UnitDistance.BinaryTower.WordPowers

@[expose] public section

/-! The last-letter derivative, in an arbitrary ambient algebra and for
any number of generators. Each local variable retains its own column. -/

namespace UnitDistance.Ihara.Ranks
open Module
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open UnitDistance.BinaryTower.Presentation
variable {B ι : Type} [Ring B] [Algebra (ZMod 2) B]


def last (x : ι → B) : List ι → ι → B
  | [] => 0
  | i :: l => fun j => if l = [] then (if j = i then 1 else 0) else x i * last x l j

def D (x : ι → B) : Free ι →ₗ[ZMod 2] (ι → B) :=
  (Finsupp.linearCombination (ZMod 2) (fun w : FreeMonoid ι => last x w.toList)).comp
    (MonoidAlgebra.coeffLinearEquiv (ZMod 2)).toLinearMap

theorem D_word (x : ι → B) (l : List ι) : D x (word X l) = last x l := by
  rw [monomial]
  simp [D]

@[simp] theorem D_one (x : ι → B) : D x 1 = 0 := D_word x []

@[simp] theorem D_X (x : ι → B) [DecidableEq ι] (i j : ι) :
    D x (X i) j = if j=i then 1 else 0 := by
  have h := congrFun (D_word x [i]) j
  by_cases he : j=i <;> simpa [last,he] using h

theorem last_append (x : ι → B) (l m : List ι) (hm : m ≠ []) (j : ι) :
    last x (l++m) j = word x l * last x m j := by
  induction l with
  | nil => simp
  | cons i l ih => simp [last,hm,ih,mul_assoc]

theorem D_product (x : ι → B) (a : Free ι) {b : Free ι} (hb : b ∈ level X 1) (j : ι) :
    D x (a*b) j = eval x a * D x b j := by
  have ha : a ∈ level X 0 := by rw [all_words]; trivial
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l,_,rfl⟩ := ha
    rw [eval_word]
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨m,hm,rfl⟩ := hb
      rw [← append,D_word,D_word,last_append _ _ _ (List.ne_nil_of_length_pos hm)]
    | zero => simp
    | add b c _ _ hb hc => simp only [mul_add,map_add,Pi.add_apply,hb,hc]
    | smul c b _ hb => simp only [mul_smul_comm,map_smul,Pi.smul_apply,hb]
  | zero => simp
  | add a b _ _ ha hb => simp only [add_mul,map_add,Pi.add_apply,ha,hb]
  | smul c a _ ha => simp only [smul_mul_assoc,map_smul,Pi.smul_apply,ha]

theorem eval_zero_of_mem {b : Free ι} (hb : b ∈ level X 1) :
    eval (0 : ι → ZMod 2) b = 0 := by
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨l,hl,rfl⟩ := hb
    cases l with
    | nil => exact False.elim (Nat.not_succ_le_zero 0 hl)
    | cons i l => simp
  | zero => simp
  | add b c _ _ hb hc => simp [hb,hc]
  | smul c b _ hb => simp [hb]

theorem D_mul (x : ι → B) (a b : Free ι) (j : ι) :
    D x (a*b) j = eval x a * D x b j + (eval (0 : ι → ZMod 2) b) • D x a j := by
  have hb : b ∈ level X 0 := by rw [all_words]; trivial
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨l,_,rfl⟩ := hb
    by_cases he : l = []
    · simp [he]
    have hm := depth X (l:=l) (n:=1) (List.length_pos_of_ne_nil he)
    rw [D_product x a hm,eval_zero_of_mem hm,zero_smul,add_zero]
  | zero => simp
  | add b c _ _ hb hc =>
    simp only [mul_add,map_add,Pi.add_apply,add_smul,hb,hc,add_add_add_comm]
  | smul c b _ hb =>
    rw [mul_smul_comm,map_smul,Pi.smul_apply,hb,map_smul,Pi.smul_apply,map_smul,
      smul_add,mul_smul_comm,smul_assoc]

theorem D_final (x : ι → B) [DecidableEq ι] (a : Free ι) (i j : ι) :
    D x (a*X i) j = if j=i then eval x a else 0 := by
  rw [D_product x a (letter X i),D_X,mul_ite,mul_one,mul_zero]

theorem eval_level (x : ι → B) {n : ℕ} {a : Free ι} (ha : a ∈ level X n) :
    eval x a ∈ level x n := by
  have he : eval x ∘ X = x := by funext i; exact eval_X x i
  have hh := map_level (eval x) X n
  rw [he] at hh
  rw [← hh]
  exact ⟨_,ha,rfl⟩

theorem D_drops (x : ι → B) {n : ℕ} {a : Free ι} (ha : a ∈ level X (n+1)) (j : ι) :
    D x a j ∈ level x n := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l,hl,rfl⟩ := ha
    change n+1 ≤ l.length at hl
    induction l using List.reverseRecOn with
    | nil => simp at hl
    | append_singleton l i _ =>
      rw [List.length_append,List.length_singleton] at hl
      rw [append,cons,nil,mul_one,D_final,eval_word]
      split
      · exact depth x (by omega)
      exact Submodule.zero_mem _
  | zero => simp
  | add a b _ _ ha hb => rw [map_add,Pi.add_apply]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul,Pi.smul_apply]; exact Submodule.smul_mem _ _ ha

end
end UnitDistance.Ihara.Ranks
