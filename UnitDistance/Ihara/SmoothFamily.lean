module

public import UnitDistance.Ihara.ResidueBasis
public import UnitDistance.Ihara.SmoothSeries
public import Mathlib.Algebra.Algebra.Pi

@[expose] public section

/-!
# Complete smooth residue families

A monic equation on the parameter gives an upper bound for its degree.
Saturation by geometric points forces equality, proving irreducibility
and bijectivity of the residue matrix together.
-/
namespace UnitDistance.Ihara.Residue
open Seed Polynomial Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

structure Family (I K : Type) [Field K] [Algebra k K] (d : ℕ) (p : k[X]) where
  a : K
  r : I → Row K
  fiber : Fiber r d
  common : ∀ i, (r i).x = a
  monic : p.Monic
  root : aeval a p = 0
  card : Nat.card K = 2^d
  mass : p.natDegree * 32 = d * Nat.card I

namespace Family
variable {I K : Type} [Field K] [Algebra k K] {d : ℕ} {p : k[X]}
  (q : Family I K d p)

abbrev F := IntermediateField.adjoin k {q.a}

def diagonal : q.F →ₐ[k] (I → K) := (Pi.constAlgHom k I K).comp q.F.val

theorem parameter : (fun i => (q.r i).x) ∈ q.diagonal.range := by
  refine ⟨⟨q.a,IntermediateField.mem_adjoin_simple_self k _⟩,?_⟩
  exact funext fun i => (q.common i).symm

theorem inverse : (fun i => (D (q.r i).x)⁻¹) ∈ q.diagonal.range := by
  have h : q.a ∈ q.F := IntermediateField.mem_adjoin_simple_self k _
  refine ⟨⟨(D q.a)⁻¹,inv_mem (add_mem (add_mem (pow_mem h _) h) (one_mem _))⟩,?_⟩
  funext i
  rw [q.common]
  rfl

theorem integral : IsIntegral k q.a := ⟨p,q.monic,q.root⟩

variable [Finite I] [Finite K]

theorem base_card :
    Nat.card q.F = 2^(minpoly k q.a).natDegree := by
  rw [Module.natCard_eq_pow_finrank (K:=k),IntermediateField.adjoin.finrank q.integral]
  simp [k]

variable [CharP K 2]

theorem bijective : Function.Bijective (eval q.diagonal q.r) := by
  apply basis q.card q.fiber q.diagonal.range (f:=q.diagonal) rfl q.parameter q.inverse _ q.mass
  rw [q.base_card]
  exact Nat.pow_le_pow_right (by decide)
    (natDegree_le_of_dvd (minpoly.dvd k q.a q.root) q.monic.ne_zero)

theorem minimal : minpoly k q.a = p := by
  have h := Nat.card_eq_of_bijective _ q.bijective
  rw [card_block,q.base_card,Nat.card_fun,q.card,← pow_mul,← pow_mul,← q.mass] at h
  have he := (Nat.pow_right_injective (by decide : 1 < 2)) h
  exact eq_of_dvd_of_natDegree_le_of_leadingCoeff (minpoly.dvd k q.a q.root) (by omega)
    ((minpoly.monic q.integral).trans q.monic.symm)

include q in
theorem irreducible : Irreducible p := q.minimal ▸ minpoly.irreducible q.integral

theorem degree : finrank k q.F = p.natDegree := by
  rw [IntermediateField.adjoin.finrank q.integral,q.minimal]

theorem lifts (i : I) :
    Nonempty (Series.Regular (Series.inc K (Series.shifted q.a)) (first q.r i)
      (q.r i).ze (q.r i).z0 (q.r i).z1 (q.r i).z2) := by
  rw [← q.common i]
  exact Series.smooth_finite (q.fiber.valid i)

end Family

def quadratic : k[X] := X^2 + X + 1
def quintic : k[X] := X^5 + X^2 + 1

theorem quadratic_monic : quadratic.Monic := by
  rw [quadratic,add_assoc]
  apply monic_X_pow_add
  exact (degree_add_le _ _).trans_lt (by norm_num)

theorem quintic_monic : quintic.Monic := by
  rw [quintic,add_assoc]
  apply monic_X_pow_add
  exact (degree_add_le _ _).trans_lt (by norm_num)

theorem quadratic_degree : quadratic.natDegree = 2 := by
  unfold quadratic
  compute_degree!

theorem quintic_degree : quintic.natDegree = 5 := by
  unfold quintic
  compute_degree!

def linear (b : Bool) : k[X] := X - C (digit k b)

theorem linear_degree (b : Bool) : (linear b).natDegree = 1 := natDegree_X_sub_C _

def split (b : Bool) : Family Five k 1 (linear b) where
  a := digit k b
  r := binaryRows (digit k b)
  fiber := finite_binary b
  common := fun _ => rfl
  monic := monic_X_sub_C _
  root := by simp [linear]
  card := by simp [k]
  mass := by rw [linear_degree,Nat.card_eq_fintype_card,card_five]

end
end UnitDistance.Ihara.Residue
