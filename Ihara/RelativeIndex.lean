module

public import Ihara.Jump

@[expose] public section

/-!
# Signed relative dimension

A positive index measures a deficit in the first space. Taking a common
lower bound makes successive changes of lattices additive.
-/

namespace Ihara.Index

open Module LinearMap
noncomputable section
set_option autoImplicit false

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {A B C : Submodule k V} {n m : ℕ}

variable {d e : ℤ}

def Rel (A B : Submodule k V) (d : ℤ) : Prop :=
  ∃ (C : Submodule k V) (m n : ℕ), Jump C A m ∧ Jump C B n ∧ d = n - (m : ℤ)

theorem Jump.rel (h : Jump A B n) : Rel A B n :=
  ⟨A, 0, n, Jump.refl A, h, by simp⟩

namespace Rel

theorem refl (A : Submodule k V) : Rel A A 0 := (Jump.refl A).rel

theorem symm (h : Rel A B d) : Rel B A (-d) := by
  obtain ⟨L,m,n,ha,hb,rfl⟩ := h
  exact ⟨L,n,m,hb,ha,by omega⟩

theorem trans (h : Rel A B d) (g : Rel B C e) : Rel A C (d + e) := by
  obtain ⟨L,a,b,ha,hb,rfl⟩ := h
  obtain ⟨R,p,q,hp,hq,rfl⟩ := g
  obtain ⟨u,_,hu⟩ := hb.inter hp.le
  obtain ⟨v,_,hv⟩ := hp.inter hb.le
  rw [inf_comm] at hv
  have := (hu.trans hp).unique (hv.trans hb)
  exact ⟨_,_,_,hv.trans ha,hu.trans hq,by omega⟩

theorem as_jump (h : Rel A B d) (hab : A ≤ B) : ∃ m, Jump A B m ∧ d = ↑m := by
  obtain ⟨_,_,_,ha,hb,rfl⟩ := h
  obtain ⟨_,_,hu,hv,he⟩ := hb.split ha.le hab
  have := hu.unique ha
  exact ⟨_,hv,by omega⟩

theorem nonneg (h : Rel A B d) (hab : A ≤ B) : 0 ≤ d := by
  obtain ⟨_,_,rfl⟩ := h.as_jump hab
  omega

theorem unique (h : Rel A B d) (g : Rel A B e) : d = e := by
  have := (h.trans g.symm).nonneg le_rfl
  have := (g.trans h.symm).nonneg le_rfl
  omega

theorem mono (h : Rel A C d) (g : Rel B C e) (hab : A ≤ B) : e ≤ d := by
  have := (h.trans g.symm).nonneg hab
  omega

theorem comap (h : Rel A B d) (f : W →ₗ[k] V) (hf : Function.Surjective f) :
    Rel (A.comap f) (B.comap f) d := by
  obtain ⟨_,_,_,ha,hb,rfl⟩ := h
  exact ⟨_,_,_,ha.comap f hf,hb.comap f hf,rfl⟩

theorem restrict (k₀ : Type*) [Field k₀] [Algebra k₀ k] [Module k₀ V]
    [IsScalarTower k₀ k V] [FiniteDimensional k₀ k] (h : Rel A B d) :
    Rel (A.restrictScalars k₀) (B.restrictScalars k₀) (finrank k₀ k * d) := by
  obtain ⟨_,_,_,ha,hb,rfl⟩ := h
  exact ⟨_,_,_,ha.restrict,hb.restrict,by simp [mul_sub]⟩

theorem pi {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    {P Q : (i : ι) → Submodule k (M i)} {d : ι → ℤ} (h : ∀ i, Rel (P i) (Q i) (d i)) :
    Rel (Submodule.pi Set.univ P) (Submodule.pi Set.univ Q) (∑ i, d i) := by
  unfold Rel at h
  choose S m n hs using h
  refine ⟨_,_,_,Jump.pi (fun i => (hs i).1), Jump.pi (fun i => (hs i).2.1),?_⟩
  simp only [Nat.cast_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (hs i).2.2

end Rel

end
end Ihara.Index
