module

public import UnitDistance.BinaryTower.TransportUltimate

public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section

/-! Frobenius and Galois on a scalar extension of a binary
algebra. We detect equality by linear forms on the second factor. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section


namespace Tensor
open scoped TensorProduct
open Module

variable (R E : Type) [Ring R] [Algebra (ZMod 2) R] [Field E] [Algebra (ZMod 2) E]
    {K : Type} [Field K] [Algebra K E]
local notation "𝔽" => ZMod 2

def extend (f : E →+* E) : E ⊗[𝔽] R →+* E ⊗[𝔽] R :=
  (Algebra.TensorProduct.map (show E →ₐ[𝔽] E from
    { f with
      commutes' := by
        intro x
        change f (algebraMap 𝔽 E x) = _
        have hx : x = 0 ∨ x = 1 := by revert x; decide
        rcases hx with rfl | rfl <;> simp })
    (AlgHom.id 𝔽 R)).toRingHom

variable [CharP E 2]

def Φ := extend R E (frobenius E 2)

variable {E}

def α (g : Gal(E/K)) := extend R E g.toRingEquiv.toRingHom

theorem sq (E : Type) [Field E] [Algebra 𝔽 E] [CharP E 2] (a : E) (b : R) :
    Φ R E (a ⊗ₜ[𝔽] b) = (a^2) ⊗ₜ[𝔽] b := rfl

theorem scalars (g : Gal(E/K)) (a : E) (b : R) :
    α R g (a ⊗ₜ[𝔽] b) = g a ⊗ₜ[𝔽] b := rfl

theorem one (K E : Type) [Field K] [Field E] [Algebra 𝔽 E] [Algebra K E] (x : E ⊗[𝔽] R) :
    α R (1 : Gal(E/K)) x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add x y hx hy => rw [map_add,hx,hy]

theorem mul (g h : Gal(E/K)) (x : E ⊗[𝔽] R) :
    α R (g*h) x = α R g (α R h x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]

def entry (f : R →ₗ[𝔽] 𝔽) (E : Type) [Field E] [Algebra 𝔽 E] :
    E ⊗[𝔽] R →ₗ[𝔽] E :=
  (TensorProduct.rid 𝔽 E).toLinearMap.comp (TensorProduct.map LinearMap.id f)

theorem entry_tmul (f : R →ₗ[𝔽] 𝔽) (a : E) (b : R) :
    entry R f E (a ⊗ₜ[𝔽] b) = (f b) • a := by simp [entry]

theorem entry_extend (f : R →ₗ[𝔽] 𝔽) (g : E →+* E) (x : E ⊗[𝔽] R) :
    entry R f E (extend R E g x) = g (entry R f E x) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | tmul a b =>
    change entry R f E (g a ⊗ₜ[𝔽] b) = _
    rw [entry_tmul,entry_tmul]
    have hh : ∀ z : 𝔽, z = 0 ∨ z = 1 := by decide
    rcases hh (f b) with h|h <;> simp [h]

theorem entry_iterate (f : R →ₗ[𝔽] 𝔽) (n : ℕ) (x : E ⊗[𝔽] R) :
    entry R f E ((Φ R E)^[n] x) = entry R f E x ^ (2^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Φ,entry_extend]
    change entry R f E ((Φ R E)^[n] x) ^ 2 = _
    rw [ih,← pow_mul,pow_succ]

theorem rebuild {I : Type} [Fintype I] (B : Basis I 𝔽 R) (x : E ⊗[𝔽] R) :
    (∑ i, entry R (B.coord i) E x ⊗ₜ[𝔽] B i) = x := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,TensorProduct.add_tmul,Finset.sum_add_distrib,ha,hb]
  | tmul a b =>
    simp only [entry_tmul,TensorProduct.smul_tmul,← TensorProduct.tmul_sum,Basis.coord_apply,
      Basis.sum_repr]

theorem fixed [Finite R] (g : Gal(E/K)) {N d : ℕ}
    (h : ∀ z : E, z^(2^N) = z → g z = z^(2^d)) (x : E ⊗[𝔽] R)
    (hx : (Φ R E)^[N] x = x) :
    α R g x = (Φ R E)^[d] x := by
  classical
  let B := Module.finBasis 𝔽 R
  rw [← rebuild R B (α R g x),← rebuild R B ((Φ R E)^[d] x)]
  apply Finset.sum_congr rfl
  intro i _
  rw [α,entry_extend,entry_iterate]
  have hh := entry_iterate R (B.coord i) N x
  rw [hx] at hh
  exact congrArg (fun z : E => z ⊗ₜ[𝔽] B i) (h _ hh.symm)

end Tensor


end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
