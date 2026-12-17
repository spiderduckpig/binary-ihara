module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

/-!
# Derivations with values in a filtered dual

The action on a functional sends its argument `b` to `b * φ a`.
Keeping the whole dual as ambient space makes the filtration condition
a linear equation, including at cutoff zero.
-/

namespace UnitDistance.Ihara.Fox
noncomputable section
set_option autoImplicit false

variable {k A B : Type*} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- Augmented derivations with values in the dual of the quotient by `F n`. -/
def Der (ε : A →ₐ[k] k) (φ : A →ₐ[k] B) (F : ℕ → Submodule k B) (n : ℕ) :
    Submodule k (A →ₗ[k] B →ₗ[k] k) where
  carrier := {d | (∀ a a' b, d (a * a') b = d a' (b * φ a) + ε a' * d a b) ∧
    (∀ a b, b ∈ F n → d a b = 0)}
  zero_mem' := by simp
  add_mem' := by
    rintro d e ⟨hd,hd'⟩ ⟨he,he'⟩
    constructor
    · intro a a' b
      simp only [LinearMap.add_apply,hd,he,mul_add,add_add_add_comm]
    · intro a b hb
      simp only [LinearMap.add_apply,hd' _ _ hb,he' _ _ hb,add_zero]
  smul_mem' := by
    rintro c d ⟨hd,hd'⟩
    constructor
    · intro a a' b
      simp only [LinearMap.smul_apply,hd,smul_eq_mul,mul_add,mul_left_comm c (ε a')]
    · intro a b hb
      simp only [LinearMap.smul_apply,hd' _ _ hb,smul_zero]

variable {ε : A →ₐ[k] k} {φ : A →ₐ[k] B} {F : ℕ → Submodule k B} {n : ℕ}

theorem mem_Der {d : A →ₗ[k] B →ₗ[k] k} :
    d ∈ Der ε φ F n ↔ (∀ a a' b, d (a * a') b = d a' (b * φ a) + ε a' * d a b) ∧
      (∀ a b, b ∈ F n → d a b = 0) := Iff.rfl

theorem Der.mul (d : Der ε φ F n) (a a' : A) (b : B) :
    d.val (a * a') b = d.val a' (b * φ a) + ε a' * d.val a b :=
  d.property.1 a a' b

theorem Der.vanish (d : Der ε φ F n) (a : A) {b : B} (hb : b ∈ F n) :
    d.val a b = 0 :=
  d.property.2 a b hb

@[simp] theorem Der.one (d : Der ε φ F n) (b : B) : d.val 1 b = 0 := by
  have h := Der.mul d 1 1 b
  rw [one_mul,map_one φ,mul_one,map_one ε,one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

end
end UnitDistance.Ihara.Fox
