module

public import UnitDistance.BinaryTower.WordPowers
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import Mathlib.RingTheory.Congruence.Hom

@[expose] public section

/-! A concrete two-sided ideal with a linear span description. This makes
both the universal property and the relation row calculation transparent. -/
namespace UnitDistance.BinaryTower.Presentation
open Module Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

variable {I : Type} (B : Set (Free I))

def ideal : Submodule k (Free I) :=
  Submodule.span k {z | ∃ a r b, r ∈ B ∧ a*r*b = z}

theorem in_ideal {r : Free I} (h : r ∈ B) : r ∈ ideal B :=
  Submodule.subset_span ⟨1,r,1,h,by simp⟩

theorem left (a : Free I) {z : Free I} (hz : z ∈ ideal B) : a*z ∈ ideal B := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨b,r,c,hr,rfl⟩ := hz
    exact Submodule.subset_span ⟨a*b,r,c,hr,by simp only [mul_assoc]⟩
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

theorem right (a : Free I) {z : Free I} (hz : z ∈ ideal B) : z*a ∈ ideal B := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨b,r,c,hr,rfl⟩ := hz
    exact Submodule.subset_span ⟨b,r,c*a,hr,by simp only [mul_assoc]⟩
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

def con : RingCon (Free I) :=
  (TwoSidedIdeal.mk' (ideal B) (Submodule.zero_mem _) (Submodule.add_mem _)
    (Submodule.neg_mem _) (fun {_ _} => left B _) (fun {_ _} => right B _)).ringCon

abbrev AlgebraOf := (con B).Quotient

def project : Free I →ₐ[k] AlgebraOf B := (con B).mkₐ k
def gen : I → AlgebraOf B := project B ∘ X

theorem onto : Function.Surjective (project B) := (con B).mk'_surjective

theorem relation {a b : Free I} : project B a = project B b ↔ a-b ∈ ideal B :=
  (con B).eq

theorem kernel {a : Free I} : project B a = 0 ↔ a ∈ ideal B := by
  rw [← map_zero (project B),relation,sub_zero]

theorem vanishes {a : Free I} (h : a ∈ B) : project B a = 0 :=
  (kernel B).mpr (in_ideal B h)

theorem whole : level (gen B) 0 = ⊤ := by
  rw [gen,← map_level,all_words]
  apply top_unique
  intro z _
  obtain ⟨a,rfl⟩ := onto B z
  exact ⟨a,trivial,rfl⟩

variable {R : Type} [Ring R] [Algebra k R]

theorem kills (φ : Free I →ₐ[k] R) (h : ∀ r ∈ B, φ r = 0) :
    ideal B ≤ LinearMap.ker φ.toLinearMap := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,r,b,hr,rfl⟩
  change φ (a*r*b) = 0
  rw [map_mul,map_mul,h r hr,mul_zero,zero_mul]

theorem descends (φ : Free I →ₐ[k] R) (h : ∀ r ∈ B, φ r = 0) :
    con B ≤ RingCon.ker φ.toRingHom := by
  intro x y hxy
  have he : φ (x-y) = 0 := kills B φ h hxy
  rwa [map_sub,sub_eq_zero] at he

def descend (φ : Free I →ₐ[k] R) (h : ∀ r ∈ B, φ r = 0) :
    AlgebraOf B →ₐ[k] R := (con B).liftₐ φ (descends B φ h)

@[simp] theorem descend_apply (φ : Free I →ₐ[k] R) (h : ∀ r ∈ B, φ r = 0) (x : Free I) :
    descend B φ h (project B x) = φ x := rfl

theorem lift (y : I → R) (h : ∀ r ∈ B, eval y r = 0) :
    ∃ π : AlgebraOf B →ₐ[k] R, ∀ i, π (gen B i) = y i :=
  ⟨descend B (eval y) h,fun i => eval_X y i⟩

theorem eval_project (z : Free I) : eval (gen B) z = project B z := by
  have hz : z ∈ level X 0 := by rw [all_words]; trivial
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨u,_,rfl⟩ := hz
    rw [eval_word,map_word]; rfl
  | zero => simp
  | add a b _ _ ha hb => rw [map_add,map_add,ha,hb]
  | smul c a _ ha => rw [map_smul,map_smul,ha]

theorem ideal_bound {n : ℕ} (hb : B ⊆ ↑(level (X : I → Free I) n)) :
    ideal B ≤ level X n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,r,b,hr,rfl⟩
  have hw (x : Free I) : x ∈ level X 0 := by rw [all_words]; trivial
  have h := mul (mul (hw a) (hb hr)) (hw b)
  rw [zero_add,add_zero] at h
  exact h

end
end UnitDistance.BinaryTower.Presentation
