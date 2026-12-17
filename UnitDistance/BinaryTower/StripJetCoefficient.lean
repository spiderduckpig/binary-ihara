module

public import UnitDistance.BinaryTower.StripJetScale
public import UnitDistance.BinaryTower.LinearLetters

/-! The length-zero, length-one and length-two word coordinates.
The degree-two coordinate has an ordered bilinear correction. -/

@[expose] public section

namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

open scoped TensorProduct Classical
open Slope Slope.Weights Module Finset
noncomputable section

namespace Reading
variable {I : Type}

def Product (a b : Free I) : Prop :=
  coefficient [] (a*b) = coefficient [] a * coefficient [] b ∧
  (∀ i, coefficient [i] (a*b) =
    coefficient [] a * coefficient [i] b + coefficient [i] a * coefficient [] b) ∧
  ∀ i j, coefficient [i,j] (a*b) = coefficient [] a * coefficient [i,j] b +
    coefficient [i,j] a * coefficient [] b + coefficient [i] a * coefficient [j] b

theorem word_product (u v : List I) : Product (word X u) (word X v) := by
  unfold Product
  rw [← append]
  simp only [read_word]
  cases u with
  | nil => simp
  | cons a l =>
    cases v with
    | nil => simp
    | cons b r =>
      cases l <;> simp
      intro i j
      split_ifs <;> simp_all

theorem product (a b : Free I) : Product a b := by
  have ha : a ∈ level X 0 := by rw [all_words]; trivial
  have hb : b ∈ level X 0 := by rw [all_words]; trivial
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨u,_,rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨v,_,rfl⟩ := hb
      exact word_product _ _
    | zero => simp [Product]
    | add b c _ _ hb hc =>
      simp only [Product,mul_add,map_add,hb.1,hc.1,hb.2.1,hc.2.1,hb.2.2,hc.2.2]
      refine ⟨trivial,fun i => ?_,fun i j => ?_⟩ <;> ring
    | smul t b _ hb =>
      simp only [Product,mul_smul_comm,map_smul,smul_eq_mul,hb.1,hb.2.1,hb.2.2]
      refine ⟨?_,fun i => ?_,fun i j => ?_⟩ <;> ring
  | zero => simp [Product]
  | add a c _ _ ha hc =>
    simp only [Product,add_mul,map_add,ha.1,hc.1,ha.2.1,hc.2.1,ha.2.2,hc.2.2]
    refine ⟨trivial,fun i => ?_,fun i j => ?_⟩ <;> ring
  | smul t a _ ha =>
    simp only [Product,smul_mul_assoc,map_smul,smul_eq_mul,ha.1,ha.2.1,ha.2.2]
    refine ⟨?_,fun i => ?_,fun i j => ?_⟩ <;> ring

theorem read_X (l : List I) (i : I) : coefficient l (X i) = if l=[i] then 1 else 0 := by
  simpa only [cons,nil,mul_one] using read_word l [i]

theorem read_one (l : List I) : coefficient l (1:Free I) = if l=[] then 1 else 0 :=
  read_word l []

theorem read_pow {a : Free I} (h : coefficient [] a = 1) (n : ℕ) :
    coefficient [] (a^n) = 1 := by
  induction n with
  | zero => simp [read_one]
  | succ n ih => rw [pow_succ,(product _ _).1,h,ih,mul_one]

end Reading

end
end UnitDistance.BinaryTower.Presentation.Cycling
