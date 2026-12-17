module

public import UnitDistance.BinaryTower.SeriesDegree
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.CharP.Algebra

@[expose] public section

/-! The word-length filtration before and after imposing relations.
All words are written in their actual multiplication order. -/
namespace UnitDistance.BinaryTower.Presentation
open Module Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

abbrev k := ZMod 2
variable {I : Type} {R S : Type} [Ring R] [Ring S]

def word (x : I → R) (w : List I) := (w.map x).prod

@[simp] theorem nil (x : I → R) : word x [] = 1 := rfl
@[simp] theorem cons (x : I → R) (i : I) (w : List I) : word x (i::w) = x i * word x w := rfl
@[simp] theorem append (x : I → R) (u v : List I) : word x (u++v) = word x u * word x v := by
  simp [word]

variable [Algebra k R] [Algebra k S]

@[simp] theorem map_word (φ : R →ₐ[k] S) (x : I → R) (w : List I) :
    φ (word x w) = word (φ ∘ x) w := by simp [word,map_list_prod]

def level (x : I → R) (n : ℕ) : Submodule k R :=
  Submodule.span k (word x '' {l | n ≤ l.length})

theorem depth (x : I → R) {n : ℕ} {l : List I} (h : n ≤ l.length) :
    word x l ∈ level x n := Submodule.subset_span ⟨l,h,rfl⟩

theorem letter (x : I → R) (i : I) : x i ∈ level x 1 := by
  simpa using depth x (n:=1) (l:=[i]) le_rfl

theorem down (x : I → R) : Antitone (level x) :=
  fun _ _ h => Submodule.span_mono (Set.image_mono fun _ hx => h.trans hx)

theorem unit (x : I → R) : (1:R) ∈ level x 0 := depth x (l:=[]) le_rfl

theorem mul {x : I → R} {i j : ℕ} {a b : R} (ha : a ∈ level x i) (hb : b ∈ level x j) :
    a*b ∈ level x (i+j) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨u,hu,rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨v,hv,rfl⟩ := hb
      rw [← append]
      exact depth x (by rw [List.length_append]; exact Nat.add_le_add hu hv)
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

theorem map_level (φ : R →ₐ[k] S) (x : I → R) (n : ℕ) :
    (level x n).map φ.toLinearMap = level (φ ∘ x) n := by
  rw [level,level,← Submodule.span_image,Set.image_image]
  simp only [AlgHom.toLinearMap_apply,map_word]

theorem weights (x : I → R) (i : ℕ → I) :
    Slope.Weights (fun n => (level x n).toAddSubgroup) (x ∘ i) :=
  ⟨unit x,fun _ _ h => down x h,fun ha hb => mul ha hb,fun _ => letter _ _⟩

abbrev Free (I : Type) := MonoidAlgebra k (FreeMonoid I)

def X (i : I) : Free I := MonoidAlgebra.single (FreeMonoid.of i) 1

theorem monomial (u : List I) :
    word X u = MonoidAlgebra.single (FreeMonoid.ofList u) 1 := by
  induction u with
  | nil => rfl
  | cons i l ih =>
    rw [cons,ih,X,MonoidAlgebra.single_mul_single,one_mul,FreeMonoid.ofList_cons]

def eval (x : I → R) : Free I →ₐ[k] R :=
  MonoidAlgebra.lift k R _ (FreeMonoid.lift x)

@[simp] theorem eval_X (x : I → R) (i : I) : eval x (X i) = x i := by
  simp [eval,X]

@[simp] theorem eval_word (x : I → R) (w : List I) : eval x (word X w) = word x w := by
  rw [map_word,show eval x ∘ X = x by funext i; exact eval_X x i]

theorem all_words (I : Type) : level (X : I → Free I) 0 = ⊤ := by
  apply top_unique
  intro a ha
  clear ha
  induction a using MonoidAlgebra.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add a b ha hb => exact Submodule.add_mem _ ha hb
  | single u c =>
    have h := Submodule.smul_mem (level X 0) c (depth X (l:=u.toList) (Nat.zero_le _))
    simpa only [monomial,FreeMonoid.ofList_toList,MonoidAlgebra.smul_single,smul_eq_mul,mul_one]
      using h

end
end UnitDistance.BinaryTower.Presentation
