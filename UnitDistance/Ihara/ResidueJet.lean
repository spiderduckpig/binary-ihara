module

public import UnitDistance.Ihara.PrincipalStep
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

/-!
# The dimension cost of an integral ideal

Keep n residue coordinates. The residue map can be extended arbitrarily
to the whole local field. A recursive lift accounts for the later
coordinates of any element chosen to represent the first residue.
-/
namespace UnitDistance.Ihara.Local
open LinearMap Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {k V R : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup R] [Module k R]

structure Digits (k V R : Type) [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup R] [Module k R] where
  whole : Submodule k V
  shift : V ≃ₗ[k] V
  embed : ∀ x ∈ whole, shift.symm x ∈ whole
  res : V →ₗ[k] R
  onto : ∀ r, ∃ x ∈ whole, res x = r
  zero : ∀ x ∈ whole, res x = 0 ↔ shift x ∈ whole

namespace Digits
variable (d : Digits k V R)

def move : Module.End k V := d.shift.toLinearMap

def jet (n : ℕ) : V →ₗ[k] (Fin n → R) :=
  LinearMap.pi fun i => d.res.comp (d.move ^ i.val)

theorem jet_zero (n : ℕ) (x : V) : d.jet (n+1) x 0 = d.res x := by
  simp [jet]

theorem jet_succ {n : ℕ} (x : V) (i : Fin n) :
    d.jet (n+1) x i.succ = d.jet n (d.shift x) i := by
  change d.res ((d.move ^ (i.val+1)) x) = d.res ((d.move ^ i.val) (d.shift x))
  rw [pow_succ,Module.End.mul_apply]
  rfl

theorem jet_onto (n : ℕ) : ∀ r : Fin n → R, ∃ x ∈ d.whole, d.jet n x = r := by
  induction n with
  | zero =>
    intro r
    exact ⟨0,d.whole.zero_mem,funext (fun i => Fin.elim0 i)⟩
  | succ n ih =>
    intro r
    obtain ⟨a,ha,hea⟩ := d.onto (r 0)
    obtain ⟨b,hb,heb⟩ := ih (fun i => r i.succ - d.jet n (d.shift a) i)
    have h' := d.embed b hb
    have hz := (d.zero _ h').mpr (by rw [d.shift.apply_symm_apply]; exact hb)
    refine ⟨a + d.shift.symm b,d.whole.add_mem ha h',?_⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [jet_zero,map_add,hz,add_zero,hea]
    · rw [jet_succ,map_add,d.shift.apply_symm_apply,map_add,Pi.add_apply,heb]
      exact add_sub_cancel _ _

theorem descend (n : ℕ) (x : V) (h : (d.move^n) x ∈ d.whole) : x ∈ d.whole := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    rw [pow_succ,Module.End.mul_apply] at h
    have hb : d.shift x ∈ d.whole := ih _ h
    simpa using d.embed _ hb

theorem jet_kernel (n : ℕ) (x : V) :
    (d.move ^ n) x ∈ d.whole ↔ x ∈ d.whole ∧ d.jet n x = 0 := by
  induction n generalizing x with
  | zero =>
    have he : d.jet 0 x = 0 := funext (fun i => Fin.elim0 i)
    simp only [pow_zero,Module.End.one_apply,he,and_true]
  | succ n ih =>
    constructor
    · intro h
      have hx := d.descend _ _ h
      rw [pow_succ,Module.End.mul_apply] at h
      obtain ⟨hb,hb'⟩ := (ih (d.shift x)).mp h
      refine ⟨hx,?_⟩
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact (d.jet_zero n x).trans ((d.zero _ hx).mpr hb)
      · exact (d.jet_succ x j).trans (congrFun hb' j)
    · rintro ⟨hx,h⟩
      rw [pow_succ,Module.End.mul_apply]
      apply (ih (d.shift x)).mpr
      constructor
      · exact (d.zero _ hx).mp ((d.jet_zero n x).symm.trans (congrFun h 0))
      · funext i
        exact (d.jet_succ x i).symm.trans (congrFun h i.succ)

theorem jet_rank [FiniteDimensional k R] (n : ℕ) :
    finrank k (Fin n → R) = n * finrank k R := by
  rw [Module.finrank_pi_fintype]
  simp

end Digits

/-- The local corrections at different places are independent. -/
theorem product_lift {I : Type} {A B C : I → Type}
    [∀ i, Zero (B i)] (p : ∀ i, A i → B i) (m : ∀ i, A i → C i)
    (h : ∀ i r, ∃ x, p i x = 0 ∧ m i x = r)
    (r : ∀ i, C i) : ∃ x : ∀ i, A i, (fun i => p i (x i)) = 0 ∧
      (fun i => m i (x i)) = r := by
  choose x hx hx' using fun i => h i (r i)
  exact ⟨x,funext hx,funext hx'⟩

end
end UnitDistance.Ihara.Local
