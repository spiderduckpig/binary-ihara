module

public import UnitDistance.BinaryTower.TransportSource

@[expose] public section

/-! The action over the pointwise stabilizer of B on every
strictly larger field of constants is nontrivial. Indeed its
fixed field has degree two over the smaller Laurent field. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section


open UnitDistance.BinaryTower.Ramification.Local
open Slope Slope.Coordinates IsLocalRing
open ValuationTheory.DiscreteValuationField ValuedExtension

variable (k : Type) [Field k] [Fintype k]
    {E B U : Type} [Field E] [Field B] [Field U] [Fintype B] [Fintype U]
    [Algebra (Laurent k) E] [FiniteDimensional (Laurent k) E] [IsGalois (Laurent k) E]
    (T : CompleteDVF.{0,0} E) (c : B →+* T.valuationSubring) (j : U →+* E)

local notation "P" => Gal(E/Laurent k)
local notation "H₀" => H k T c

def clockKernel : Subgroup H₀ where
  carrier := {g | ∀ b, (g:P) (j b) = j b}
  one_mem' _ := rfl
  mul_mem' {g x} hg hx b := by
    change (g:P) ((x:P) (j b)) = j b
    rw [hx b,hg b]
  inv_mem' {g} hg b := (g:P).injective (by rw [hg b]; exact (g:P).apply_symm_apply _)

theorem clock_proper (hH : (H₀).index = 2)
    (hu : (Fintype.card k)^2 < Fintype.card U) :
    ∃ g, g ∉ clockKernel k T c j := by
  by_contra! h
  let D := IntermediateField.fixedField H₀
  have hd : Module.finrank (Laurent k) D = 2 := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact (Nat.card_congr (IsGalois.normalAutEquivQuotient H₀).toEquiv).symm.trans hH
  let w : U →+* D := j.codRestrict D.toSubring (fun b =>
    (IntermediateField.mem_fixedField_iff _ _).mpr (fun g hg => h ⟨g,hg⟩ b))
  let V := laurentBase k
  obtain ⟨W,hW,_⟩ := exists_integralClosure_standard_fundamental_identity (L:=D) V
  have hb : Nat.card V.residueField = Fintype.card k := by
    rw [Nat.card_congr (residueEquiv k).toEquiv,Nat.card_eq_fintype_card]
  let f := residueDegree V.toDVF W.toDVF
  have hq := (Fintype.one_lt_card : 1 < Fintype.card k)
  have hw : Nat.card W.residueField = (Fintype.card k)^f :=
    residue_size V W hq hb
  have hf : f ≤ 2 := by
    have he := degree_formula V W
    rw [hd] at he
    exact (Nat.le_mul_of_pos_left f (index_pos V W)).trans_eq he.symm
  let : Finite W.residueField := Nat.finite_of_card_ne_zero
    (by rw [hw]; exact pow_ne_zero _ Fintype.card_ne_zero)
  have hh : Nat.card U ≤ Nat.card W.residueField :=
    Nat.card_le_card_of_injective _ ((residue W.valuationSubring).comp (integral_constants W w)).injective
  rw [Nat.card_eq_fintype_card,hw] at hh
  exact hu.not_ge (hh.trans ((Nat.pow_le_pow_iff_right hq).mpr hf))

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
