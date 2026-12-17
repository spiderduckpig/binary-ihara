module

public import UnitDistance.Ihara.SeriesField
public import UnitDistance.Ihara.Recover
public import UnitDistance.Ihara.SeedField
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.CharP.Algebra

@[expose] public section

/-!
# A concrete separating degree-32 field with its cubic branch

The ambient field is the Laurent series field over the cubic residue
field. It contains the last generator exactly as its uniformizer. In
particular it contains the entire seed with its cubic embedding.
-/

namespace UnitDistance.Ihara.Series
open PowerSeries LaurentSeries WithZero Seed Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

scoped instance powerChar (K : Type) [Field K] [CharP K 2] : CharP K⟦X⟧ 2 :=
  charP_of_injective_ringHom (PowerSeries.C (R:=K)).injective 2

scoped instance seriesChar (K : Type) [Field K] [CharP K 2] : CharP K⸨X⸩ 2 :=
  charP_of_injective_ringHom (inc_inj (k:=K)) 2

scoped instance seriesPrime (K : Type) [Field K] [CharP K 2] :
    Algebra (ZMod 2) K⸨X⸩ := ZMod.algebra _ 2

scoped instance cubicFact : Fact (Irreducible cubic) := ⟨cubic_irreducible⟩

abbrev Eight := AdjoinRoot cubic

scoped instance eightChar : CharP Eight 2 :=
  charP_of_injective_ringHom (algebraMap (ZMod 2) Eight).injective 2

def alpha : Eight := AdjoinRoot.root cubic

theorem alpha_root : D alpha = 0 := by
  rw [← cubic_eval,alpha,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]

theorem eight_rank : finrank (ZMod 2) Eight = 3 := by
  rw [(AdjoinRoot.powerBasis cubic_irreducible.ne_zero).finrank]
  exact cubic_degree

scoped instance eightFiniteDim : FiniteDimensional (ZMod 2) Eight :=
  (AdjoinRoot.powerBasis cubic_irreducible.ne_zero).finite

scoped instance eightFinite : Finite Eight := Module.finite_of_finite (ZMod 2)

theorem eight_card : Nat.card Eight = 8 := by
  letI := Fintype.ofFinite Eight
  rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=ZMod 2),eight_rank,ZMod.card]
  decide

variable {K : Type} [Field K] [CharP K 2]

structure CubicBranch (a : K) where
  x : K⸨X⸩
  roots : Roots x
  lift : K⟦X⟧
  lift_eq : inc K lift = x
  residue : constantCoeff lift = a
  small : val K (D x) < 1
  uniformizer : roots.s = param K

theorem cubic_branch {a : K} (ha : D a = 0) : Nonempty (CubicBranch a) := by
  letI : IsAdicComplete (atZero K) K⟦X⟧ := by unfold atZero; infer_instance
  have hc : D (C a) = 0 := by simpa [D] using congrArg (C (R:=K)) ha
  obtain ⟨x,hx,hd,b,hb⟩ := Seed.cubic_chart (inc K) hc
    (show (X : K⟦X⟧) ∈ atZero K from Ideal.subset_span (Set.mem_singleton _)) (param_ne K)
  rw [atZero_iff,map_sub,constantCoeff_C,sub_eq_zero] at hx
  rw [atZero_iff,← small_iff] at hd
  have hdx : inc K (D x) = D (inc K x) := by simp only [D,map_add,map_pow,map_one]
  exact ⟨⟨inc K x,b,x,rfl,hx,hdx ▸ hd,hb⟩⟩

namespace CubicBranch
variable {a : K} (p : CubicBranch a)

theorem transc : Transcendental (ZMod 2) p.x := by
  have hd := transcendental_small (val K) p.roots.hd p.small
  intro h
  exact hd (((h.pow 3).add h).add isAlgebraic_one)

theorem orders : p.roots.Orders (val K) :=
  p.roots.orders (by rw [← p.lift_eq]; exact integral _) p.small

theorem cubic_value : val K (D p.x) = exp (-32 : ℤ) := by
  rw [← p.orders.power,p.uniformizer,val_param,← exp_nsmul]
  norm_num

theorem different_value : val K p.roots.derivativeProduct = exp (-120 : ℤ) := by
  rw [p.orders.derivatives,p.uniformizer,val_param,← exp_nsmul]
  norm_num

theorem seed :
    FiniteDimensional (rational p.x) p.roots.baseField ∧
    Algebra.IsSeparable (rational p.x) p.roots.baseField ∧
    finrank (rational p.x) p.roots.baseField = 32 ∧
    IntermediateField.adjoin (rational p.x) {param K} = p.roots.baseField := by
  rw [← p.uniformizer]
  exact p.roots.field_spec p.transc

end CubicBranch

def binary : CubicBranch alpha := Classical.choice (cubic_branch alpha_root)

theorem concrete :
    Nat.card Eight = 8 ∧ Transcendental (ZMod 2) binary.x ∧
    finrank (rational binary.x) binary.roots.baseField = 32 ∧
    val Eight (D binary.x) = exp (-32 : ℤ) ∧
    val Eight binary.roots.derivativeProduct = exp (-120 : ℤ) :=
  ⟨eight_card,binary.transc,binary.seed.2.2.1,binary.cubic_value,binary.different_value⟩

end
end UnitDistance.Ihara.Series
