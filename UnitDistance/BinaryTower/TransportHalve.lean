module

public import UnitDistance.BinaryTower.TransportMarked
public import UnitDistance.BinaryTower.TransportRoots

@[expose] public section

/-! Iterate marked descent through the exact square-root steps.
The common parameter, typically a residue-field identification,
is chosen only once. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section


open UnitDistance.MixedTower.Local
open LocalFieldTheory RamificationTheory RamificationTheory.LocalField
open RamificationTheory.HilbertRamification.Higher
open RamificationTheory.DiscreteValuationField
open scoped ValuativeRel
open Finset
open ValuationTheory.DiscreteValuationField


variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {D P X H : Type} [Field D] [Algebra F D] [Group P]
    (r : X → D) (R : H → X → P → Prop) (z : ℝ)

def MarkedAt (k : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [Algebra F K] [FiniteDimensional F K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Valuation.HasExtension (ValuativeRel.valuation F) (ValuativeRel.valuation K)],
    Nat.card (localCompleteDVF K).residueField = Nat.card (localCompleteDVF F).residueField →
    ∀ π : (localCompleteDVF K).valuationSubring, Irreducible π → π^k = 2 →
      ∃ h : H, Marked K F r (R h) z

theorem marked_halve (hz : 0 ≤ z) (hs : z < 2) {k : ℕ} (hk : 0 < k)
    (h : MarkedAt F r R z (2*k)) : MarkedAt F r R z k := by
  intro K _ _ _ _ _ _ _ _ hq t ht hd
  let B := localCompleteDVF K
  obtain ⟨L,hL,ha,hf,x,hx,hn⟩ := square_field (t:K)
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let : NontriviallyNormedField L := finiteExtensionSpectralNormedField K L
  let : ValuativeRel L := finiteExtensionSpectralValuativeRel K L
  let : IsNonarchimedeanLocalField L := finiteExtensionSpectralIsNonarchimedeanLocalField K L
  let : Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L) :=
    finiteExtensionSpectralValuation_hasExtension K L
  let T := localCompleteDVF L
  let : B.valuation.HasExtension T.valuation := localCompleteDVFValuation_hasExtension K L
  obtain ⟨u,hu⟩ := integral_root B T (t:=t) hx
  obtain ⟨he,hf',hr,hi⟩ := quadratic_index B T ht hu hn
  let : Algebra.IsQuadraticExtension K L := {finrank_eq_two' := hr}
  have hcard : Nat.card T.residueField = Nat.card (localCompleteDVF F).residueField :=
    (Nat.card_congr (Equiv.ofBijective _ (residue_onto B T hf'))).symm.trans hq
  have hu' : u^(2*k) = 2 := by rw [pow_mul,hu,← map_pow,hd,map_ofNat]
  let : Algebra F L := ((algebraMap K L).comp (algebraMap F K)).toAlgebra
  let : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : FiniteDimensional F L := FiniteDimensional.trans F K L
  let : Valuation.HasExtension (ValuativeRel.valuation F) (ValuativeRel.valuation L) := by
    refine ⟨?_⟩
    rw [Valuation.isEquiv_iff_val_le_one]
    intro y
    change ValuativeRel.valuation F y ≤ 1 ↔ ValuativeRel.valuation L (algebraMap F L y) ≤ 1
    rw [IsScalarTower.algebraMap_apply F K L,
      Valuation.HasExtension.val_map_le_one_iff (ValuativeRel.valuation K) (ValuativeRel.valuation L),
      Valuation.HasExtension.val_map_le_one_iff (ValuativeRel.valuation F) (ValuativeRel.valuation K)]
  obtain ⟨a,ha'⟩ := h L hcard u hi hu'
  refine ⟨a,descend_marked K L hz hs ?_ ha'⟩
  let U := chosenLocalExtensionCompleteDVF K L
  let huq : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      B.toDVF U.toDVF := chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension K L
  exact full_upper B U huq (full_at_root B U huq ht hx hn hk hd)


theorem marked_from_eight (hz : 0 ≤ z) (hs : z < 2) (h : MarkedAt F r R z 8) :
    MarkedAt F r R z 1 :=
  marked_halve F r R z hz hs (by decide) (marked_halve F r R z hz hs (by decide)
    (marked_halve F r R z hz hs (by decide) h))

theorem marked_unramified [CharZero F] (hz : 0 ≤ z) (hs : z < 2)
    (hu : Irreducible (2:(localCompleteDVF F).valuationSubring))
    (h : MarkedAt F r R z 8) : ∃ a, Marked F F r (R a) z := by
  let : Valuation.HasExtension (ValuativeRel.valuation F) (ValuativeRel.valuation F) := by
    refine ⟨?_⟩
    rw [Valuation.isEquiv_iff_val_le_one]
    intro x
    exact Iff.rfl
  exact marked_from_eight F r R z hz hs h F rfl _ hu (pow_one _)

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
