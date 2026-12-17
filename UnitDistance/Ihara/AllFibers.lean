module

public import UnitDistance.Ihara.SmoothFamily
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

/-!
# The five smooth fibers over the rational line

One field is used for each residue degree. At infinity the residue matrix
is the same as at zero after dividing w by D.
-/
namespace UnitDistance.Ihara.Residue
open Seed Series Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 2600

abbrev Ω := AlgebraicClosure k
abbrev field8 := Seed.fixed Ω 8
abbrev field10 := Seed.fixed Ω 10

scoped instance fixedPrime (d : ℕ) : Algebra k (Seed.fixed Ω d) :=
  ZMod.algebra _ 2

scoped instance finite8 : Finite field8 := fixed_finite Ω (by decide : 8 ≠ 0)
scoped instance finite10 : Finite field10 := fixed_finite Ω (by decide : 10 ≠ 0)

theorem exists8 : Nonempty (Family (Unit × Three) field8 8 quadratic) := by
  obtain ⟨t,h⟩ := exists283 (K:=Ω)
  have hf := (Certificate.fiber8 h).restrict
  let i : Unit × Three := ((),false,false,false)
  let a := (((Certificate.rows8 t i.1).toggle i.2).restrict
    ((Certificate.fiber8 h).period i)).x
  refine ⟨⟨a,_,hf,fun _ => rfl,quadratic_monic,?_,fixed_card Ω (by decide : 8 ≠ 0),?_⟩⟩
  · simp only [quadratic,map_add,map_pow,map_one,aeval_X]
    exact Subtype.ext (second_at h)
  · rw [quadratic_degree,Nat.card_eq_fintype_card,Fintype.card_prod,card_three]
    simp

theorem exists10 : Nonempty (Family (Bool × Three) field10 10 quintic) := by
  obtain ⟨t,h⟩ := exists1033 (K:=Ω)
  have hf := (Certificate.fiber10 h).restrict
  let i : Bool × Three := (false,false,false,false)
  let a := (((Certificate.rows10 t i.1).toggle i.2).restrict
    ((Certificate.fiber10 h).period i)).x
  refine ⟨⟨a,_,hf,fun _ => rfl,quintic_monic,?_,fixed_card Ω (by decide : 10 ≠ 0),?_⟩⟩
  · simp only [quintic,map_add,map_pow,map_one,aeval_X]
    exact Subtype.ext (fifth_at h)
  · rw [quintic_degree,Nat.card_eq_fintype_card,Fintype.card_prod,card_three]
    simp

def eight : Family (Unit × Three) field8 8 quadratic := Classical.choice exists8

def ten : Family (Bool × Three) field10 10 quintic := Classical.choice exists10

theorem irreducibles : Irreducible quadratic ∧ Irreducible quintic :=
  ⟨eight.irreducible,ten.irreducible⟩

theorem infinity_first (i : Five) : first (split false).r i = digit k i.1 := by
  change digit k i.1/D 0 = _
  simp [D]

theorem all_smooth :
    (∀ b : Bool, Function.Bijective (eval (split b).diagonal (split b).r)) ∧
    Function.Bijective (eval eight.diagonal eight.r) ∧
    Function.Bijective (eval ten.diagonal ten.r) ∧
    (∀ b i, Nonempty (Regular (inc k (shifted (split b).a)) (first (split b).r i)
      ((split b).r i).ze ((split b).r i).z0 ((split b).r i).z1 ((split b).r i).z2)) ∧
    (∀ i, Nonempty (Regular (inc field8 (shifted eight.a)) (first eight.r i)
      (eight.r i).ze (eight.r i).z0 (eight.r i).z1 (eight.r i).z2)) ∧
    (∀ i, Nonempty (Regular (inc field10 (shifted ten.a)) (first ten.r i)
      (ten.r i).ze (ten.r i).z0 (ten.r i).z1 (ten.r i).z2)) ∧
    (∀ i, Nonempty (Regular (param k)⁻¹ (first (split false).r i)
      ((split false).r i).ze ((split false).r i).z0
      ((split false).r i).z1 ((split false).r i).z2)) := by
  refine ⟨fun b => (split b).bijective,eight.bijective,ten.bijective,
    fun b => (split b).lifts,eight.lifts,ten.lifts,fun i => ?_⟩
  rw [infinity_first]
  exact smooth_infinity i

end
end UnitDistance.Ihara.Residue
