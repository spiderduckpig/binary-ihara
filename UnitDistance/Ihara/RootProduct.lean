module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# A polynomial for a finite additive subgroup

For a translation kernel V, P_V(z) is a uniform pole for the next field.
We will need both its exact value and its covariance under Frobenius lifts.
The additive identity follows by interpolation at the elements of V.
-/
namespace UnitDistance.Ihara.Local
open Polynomial Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {K : Type} [Field K] (V : AddSubgroup K) [Fintype V]

def rootProduct (z : K) : K := ∏ v : V, (z - (v:K))

theorem root_zero_iff {z : K} : rootProduct V z = 0 ↔ z ∈ V := by
  rw [rootProduct,Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨v,_,hv⟩
    exact (sub_eq_zero.mp hv).symm ▸ v.property
  · intro hz
    exact ⟨⟨z,hz⟩,mem_univ _,sub_self _⟩

@[simp] theorem root_zero : rootProduct V 0 = 0 := (root_zero_iff V).mpr V.zero_mem

theorem root_period (z : K) (v : V) : rootProduct V (z + (v:K)) = rootProduct V z := by
  apply Fintype.prod_equiv (Equiv.subRight v)
  intro w
  change z + (v:K) - (w:K) = z - ((w-v : V) : K)
  rw [AddSubgroup.coe_sub]
  abel

def shifted (y : K) : K[X] := ∏ v : V, (X - C ((v:K)-y))

theorem shifted_monic (y : K) : (shifted V y).Monic :=
  monic_prod_X_sub_C (fun v : V => (v:K)-y) univ

theorem shifted_degree (y : K) : (shifted V y).degree = Fintype.card V := by
  rw [shifted,degree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp only [degree_X_sub_C]
  simp

theorem shifted_eval (x y : K) : (shifted V y).eval x = rootProduct V (x+y) := by
  rw [shifted,Polynomial.eval_prod,rootProduct]
  apply Finset.prod_congr rfl
  intro v _
  rw [eval_sub,eval_X,eval_C]
  abel

theorem shifted_add (y : K) : shifted V y = shifted V 0 + C (rootProduct V y) := by
  have hlt : (C (rootProduct V y)).degree < (shifted V 0).degree := by
    refine degree_C_le.trans_lt ?_
    rw [shifted_degree]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  apply Polynomial.eq_of_degree_le_of_eval_index_eq (univ : Finset V)
    (v:=fun a : V => (a:K)) Subtype.val_injective.injOn
  · rw [shifted_degree,card_univ]
  · rw [degree_add_eq_left_of_degree_lt hlt,shifted_degree,shifted_degree]
  · rw [(shifted_monic V y).leadingCoeff,((shifted_monic V 0).add_of_left hlt).leadingCoeff]
  · intro i _
    have hi := (root_zero_iff V).mpr i.property
    rw [eval_add,eval_C,shifted_eval,shifted_eval,add_zero,hi,zero_add,add_comm,root_period]

theorem root_add (x y : K) : rootProduct V (x+y) = rootProduct V x + rootProduct V y := by
  rw [← shifted_eval,shifted_add,eval_add,eval_C,shifted_eval,add_zero]

theorem root_map (σ : K ≃+* K) (hσ : ∀ x, σ x ∈ V ↔ x ∈ V) (z : K) :
    σ (rootProduct V z) = rootProduct V (σ z) := by
  let e : V ≃ V :=
    { toFun := fun x => ⟨σ x,(hσ _).mpr x.property⟩
      invFun := fun x => ⟨σ.symm x,(hσ _).mp (by simpa using x.property)⟩
      left_inv := fun _ => Subtype.ext (σ.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (σ.apply_symm_apply _) }
  rw [rootProduct,rootProduct,map_prod]
  apply Fintype.prod_equiv e
  intro i
  exact map_sub σ z (i:K)

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : Valuation K Γ)

theorem root_pole (hz : ∀ v : V, ν (v:K) ≤ 1) {z : K} (hp : 1 < ν z) :
    ν (rootProduct V z) = (ν z)^(Fintype.card V) := by
  rw [rootProduct,map_prod]
  have h : ∀ v : V, ν (z - (v:K)) = ν z :=
    fun v => ν.map_sub_eq_of_lt_left ((hz v).trans_lt hp)
  simp only [h,prod_const,card_univ]

/-- Normalize the unique nonzero coset of an index-two subgroup to 1. -/
def primitive (a z : K) := rootProduct V z / rootProduct V a

theorem primitive_add (a x y : K) :
    primitive V a (x+y) = primitive V a x + primitive V a y := by
  simp only [primitive,root_add,add_div]

theorem primitive_zero (a : K) {z : K} (hz : z ∈ V) : primitive V a z = 0 := by
  rw [primitive,(root_zero_iff V).mpr hz,zero_div]

theorem primitive_one {a z : K} (ha : a ∉ V) (hz : z-a ∈ V) : primitive V a z = 1 := by
  have h : rootProduct V z = rootProduct V a := by
    have he := root_period V a ⟨z-a,hz⟩
    change rootProduct V (a+(z-a)) = _ at he
    rwa [show a+(z-a) = z by abel] at he
  rw [primitive,h,div_self (mt (root_zero_iff V).mp ha)]

theorem primitive_action {a : K} (σ : K ≃+* K) (hσ : ∀ x, σ x ∈ V ↔ x ∈ V)
    (ha : σ a - a ∈ V) (z : K) :
    σ (primitive V a z) = primitive V a z + primitive V a (σ z - z) := by
  have he : rootProduct V (σ a) = rootProduct V a := by
    have h := root_period V a ⟨σ a - a,ha⟩
    change rootProduct V (a+(σ a-a)) = _ at h
    rwa [show a+(σ a-a) = σ a by abel] at h
  rw [← primitive_add,show z + (σ z - z) = σ z by abel,primitive,primitive,map_div₀,root_map V σ hσ,
    root_map V σ hσ,he]

end
end UnitDistance.Ihara.Local
