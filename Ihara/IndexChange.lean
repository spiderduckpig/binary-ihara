module

public import Ihara.RelativeIndex

@[expose] public section

/-!
# Changing the target lattice of a linear map

Enlarging the lattice increases the kernel and decreases the cokernel. The
sum of the two changes equals the dimension of the enlargement.
-/

namespace Ihara.Index

open Module LinearMap
noncomputable section
set_option autoImplicit false

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {A B C : Submodule k V} {n m : ℕ}

namespace Jump

theorem of_comap (f : W →ₗ[k] V) (hf : Function.Surjective f)
    (h : Jump (A.comap f) (B.comap f) n) : Jump A B n := by
  have := h.finite
  let a : B.comap f →ₗ[k] B := f.restrict (fun _ hx => hx)
  have ha : Function.Surjective a := by
    rintro ⟨x,hx⟩
    obtain ⟨y,rfl⟩ := hf x
    exact ⟨⟨y,hx⟩, rfl⟩
  let e := projectEquiv (A := A.comap f) ((project A B).comp a)
    ((project_surj A B).comp ha) (fun x => project_eq_zero (a x))
  refine ⟨?_, .of_injective e.symm.toLinearMap e.symm.injective, e.symm.finrank_eq.trans h.dim⟩
  intro x hx
  obtain ⟨y,rfl⟩ := hf x
  exact h.le (show y ∈ A.comap f from hx)

theorem bot_iff : Jump ⊥ B n ↔ FiniteDimensional k B ∧ finrank k B = n := by
  let e := projectEquiv (A := (⊥ : Submodule k V)) (LinearMap.id : B →ₗ[k] B)
    Function.surjective_id (fun x => by simp)
  constructor
  · intro h
    have := h.finite
    exact ⟨.of_injective e.symm.toLinearMap e.symm.injective, e.symm.finrank_eq.trans h.dim⟩
  · rintro ⟨hf,hd⟩
    exact ⟨bot_le,.of_injective e.toLinearMap e.injective,e.finrank_eq.trans hd⟩

theorem top_iff : Jump A ⊤ n ↔ FiniteDimensional k (V ⧸ A) ∧ finrank k (V ⧸ A) = n := by
  have h : Gap A ⊤ = ⊤ := (Submodule.map_mkQ_eq_top A _).mpr (sup_top_eq _)
  constructor
  · intro j
    have hd := j.dim
    have hf := j.finite
    rw [h] at hf hd
    exact ⟨.of_surjective Submodule.topEquiv.toLinearMap Submodule.topEquiv.surjective,
      (finrank_top k (V ⧸ A)).symm.trans hd⟩
  · rintro ⟨hf,hd⟩
    refine ⟨le_top,?_,?_⟩ <;> rw [h]
    · infer_instance
    · rwa [finrank_top]

theorem change (h : Jump A B n) (f : W →ₗ[k] V) :
    ∃ a b, Jump (A.comap f) (B.comap f) a ∧ Jump (A ⊔ range f) (B ⊔ range f) b ∧
      a + b = n := by
  let D := B ⊓ (A ⊔ range f)
  obtain ⟨a,b,ha,hb,he⟩ := h.split (show A ≤ D from le_inf h.le le_sup_left) inf_le_left
  have := ha.finite
  let p : (B.comap f) →ₗ[k] D := f.restrict
    (fun x hx => ⟨hx,Submodule.mem_sup_right (show f x ∈ range f from ⟨x,rfl⟩)⟩)
  have hp : Function.Surjective ((project A D).comp p) := by
    rintro ⟨_,x,hx,rfl⟩
    obtain ⟨y,hy,_,⟨z,rfl⟩,hyz⟩ := Submodule.mem_sup.mp hx.2
    have hz : f z ∈ B := (B.add_mem_iff_right (h.le hy)).mp (hyz ▸ hx.1)
    refine ⟨⟨z,hz⟩,Subtype.ext ?_⟩
    change A.mkQ (f z) = A.mkQ x
    rw [← hyz,map_add,show A.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hy, zero_add]
  refine ⟨a,b,realize (Submodule.comap_mono h.le) _ hp
    (fun x => project_eq_zero (p x)) ha.dim,?_,he⟩
  let q : B →ₗ[k] (Gap (A ⊔ range f) (B ⊔ range f)) :=
    (project _ _).comp (Submodule.inclusion le_sup_left)
  have hq : Function.Surjective q := by
    rintro ⟨_,x,hx,rfl⟩
    obtain ⟨y,hy,z,hz,hyz⟩ := Submodule.mem_sup.mp hx
    refine ⟨⟨y,hy⟩,Subtype.ext ?_⟩
    change (A ⊔ range f).mkQ y = (A ⊔ range f).mkQ x
    rw [← hyz,map_add,show (A ⊔ range f).mkQ z = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right hz), add_zero]
  let e := projectEquiv (A := D) q hq (fun x => by simp [q,D,x.property])
  have := hb.finite
  exact ⟨sup_le_sup_right h.le _, .of_injective e.symm.toLinearMap e.symm.injective,
    e.symm.finrank_eq.trans hb.dim⟩

end Jump

end
end Ihara.Index
