module

public import UnitDistance.BinaryTower.OrbitModel
public import UnitDistance.BinaryTower.HighBase
public import Mathlib.FieldTheory.SplittingField.Construction

@[expose] public section

/-! The integral roots of a monic lift form a faithful Galois set
in its splitting field. Repeated roots are allowed. -/
namespace UnitDistance.BinaryTower.Ramification.Compare
open ValuationTheory IsDiscreteValuationRing IsLocalRing Finset
set_option autoImplicit false
set_option maxHeartbeats 1090000
noncomputable section

open Polynomial ValuationTheory.DiscreteValuationField
open LocalFieldTheory RamificationTheory.HilbertRamification.Higher
open scoped ValuativeRel

variable (K L : Type) [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [FiniteDimensional K L] [IsGalois K L]

local notation "B" => localCompleteDVF K
local notation "T" => chosenLocalExtensionCompleteDVF K L
local notation "A" => CompleteDVF.valuationSubring B
local notation "O" => CompleteDVF.valuationSubring T
local notation "hK" => chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension K L
local notation "v" => valuationSubringAutOfUniqueExtension hK
local notation "r" => algebraMap A O
local notation "j" => algebraMap A K
local notation "i" => algebraMap K L

theorem lift_integral {p : Polynomial A} (hp : p.Monic) {x : L} (hx : ((p.map j).map i).IsRoot x) :
    ∃ b : O, (b:L) = x ∧ (p.map r).IsRoot b := by
  have he : ((p.map j).map i) = p.map (algebraMap A L) := by rw [Polynomial.map_map]; rfl
  rw [he,IsRoot,eval_map_algebraMap] at hx
  let : IsIntegralClosure O A L := chosenLocalExtensionCompleteDVF_isIntegralClosure K L
  have hi : IsIntegral A x := ⟨p,hp,hx⟩
  obtain ⟨b,hb⟩ := (IsIntegralClosure.isIntegral_iff («A»:=O) (R:=A) («B»:=L)).mp hi
  refine ⟨b,hb,?_⟩
  have hinj : Function.Injective (algebraMap O L) := fun _ _ h => Subtype.ext h
  rw [IsRoot]
  apply hinj
  rw [map_zero,← eval₂_hom,← eval_map,Polynomial.map_map,hb,eval_map]
  exact hx

theorem lift_exists {p : Polynomial A} [IsSplittingField K L (p.map j)] (hp : p.Monic)
    (hn : 0 < p.natDegree) : ∃ b : O, (p.map r).IsRoot b := by
  have hd : 0 < ((p.map j).map i).natDegree := by
    rwa [(hp.map j).natDegree_map,hp.natDegree_map]
  obtain ⟨x,hx⟩ := (IsSplittingField.splits L (p.map j)).exists_eval_eq_zero
    (natDegree_pos_iff_degree_pos.mp hd).ne'
  obtain ⟨b,_,hb⟩ := lift_integral K L hp hx
  exact ⟨b,hb⟩

theorem lift_faithful {p : Polynomial A} [IsSplittingField K L (p.map j)] (hp : p.Monic) (g : Gal(L/K))
    (hg : ∀ b : O, (p.map r).IsRoot b → v g b = b) : g = 1 := by
  apply AlgEquiv.ext
  intro x
  change g x = x
  have ht : x ∈ Algebra.adjoin K ((p.map j).rootSet L) := by
    rw [IsSplittingField.adjoin_rootSet]; exact Algebra.mem_top
  refine Algebra.adjoin_induction (p:=fun y _ => g y = y) ?_ (fun _ => g.commutes _) ?_ ?_ ht
  · intro y hy
    have hr : ((p.map j).map i).IsRoot y := by
      rw [IsRoot,eval_map_algebraMap]
      exact aeval_eq_zero_of_mem_rootSet hy
    obtain ⟨b,rfl,hb⟩ := lift_integral K L hp hr
    exact congrArg (fun z : O => (z:L)) (hg b hb)
  · intro a b _ _ ha hb; rw [map_add,ha,hb]
  · intro a b _ _ ha hb; rw [map_mul,ha,hb]

end
end UnitDistance.BinaryTower.Ramification.Compare
