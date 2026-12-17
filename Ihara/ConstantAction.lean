module

public import Ihara.Carry
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section

/-!
# Constant-field automorphisms and translation coordinates

Choose the cyclic identification sending arithmetic Frobenius to one.
The resulting action on translation parameters is the power of the
Frobenius shear used in the multiplication formula.
-/

namespace Ihara
noncomputable section
set_option autoImplicit false
open FiniteField

namespace ConstantAction

variable (k N : Type) [Field k] [Fintype k] [Field N] [Algebra k N] [Finite N]
    (m : ℕ) (hc : Nat.card N = Fintype.card k ^ m)

theorem generator (x : Gal(N/k)) :
    x ∈ Subgroup.zpowers (frobeniusAlgEquivOfAlgebraic k N) := by
  obtain ⟨n,hn⟩ := (bijective_frobeniusAlgEquivOfAlgebraic_pow k N).surjective x
  exact ⟨n,hn⟩

include hc in
theorem card : Nat.card Gal(N/k) = m := by
  rw [← orderOf_eq_card_of_forall_mem_zpowers (generator k N),
    orderOf_frobeniusAlgEquivOfAlgebraic]
  apply Nat.pow_right_injective (Fintype.one_lt_card : 1 < Fintype.card k)
  rw [Module.natCard_eq_pow_finrank (K := k),Nat.card_eq_fintype_card] at hc
  exact hc

def exponent (hc : Nat.card N = Fintype.card k ^ m) :
    Gal(N/k) ≃* Multiplicative (ZMod m) :=
  (zmodMulEquivOfGenerator (generator k N) (card k N m hc)).symm

theorem exponent_frobenius :
    exponent k N m hc (frobeniusAlgEquivOfAlgebraic k N) = Multiplicative.ofAdd 1 :=
  zmodMulEquivOfGenerator_symm_apply_generator _ _

theorem recover [NeZero m] (σ : Gal(N/k)) :
    frobeniusAlgEquivOfAlgebraic k N ^ (exponent k N m hc σ).toAdd.val = σ := by
  apply (exponent k N m hc).injective
  rw [map_pow,exponent_frobenius,← ofAdd_nsmul,nsmul_eq_mul,mul_one,
    ZMod.natCast_zmod_val]
  rfl

theorem action [NeZero m] (σ : Gal(N/k)) (x : N) :
    σ x = x^(Fintype.card k ^ (exponent k N m hc σ).toAdd.val) := by
  have h := DFunLike.congr_fun (recover k N m hc σ) x
  rw [AlgEquiv.coe_pow,coe_frobeniusAlgEquivOfAlgebraic_iterate] at h
  exact h.symm

end ConstantAction

namespace Binary

variable (d : ℕ) (k N : Type) [Field k] [Fintype k] [Field N] [CharP N 2]
    [Algebra k N] [Finite N] (hk : Fintype.card k = 2^d)
    (hc : Nat.card N = Fintype.card k ^ 4)

omit [Finite N] in
theorem frob_iterate (x : translations d N) (n : ℕ) :
    ((frob d N)^[n] x).val = x.val^((2^d)^n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',frob_apply,ih,pow_succ,pow_mul]

include hk in
theorem translation_action (σ : Gal(N/k)) (x : translations d N) :
    σ x.val = ((frob d N)^[(ConstantAction.exponent k N 4 hc σ).toAdd.val] x).val := by
  rw [ConstantAction.action k N 4 hc σ,frob_iterate]
  exact congrArg (fun a : ℕ => x.val ^ (a ^ (ConstantAction.exponent k N 4 hc σ).toAdd.val)) hk

end Binary
end
end Ihara
