module

public import UnitDistance.BinaryTower.HighBase

@[expose] public section

/-! Two exact square-root steps and the auxiliary third step.

Keep the chosen root of 2. The residue cardinal is arbitrary, so the
same statement applies at the fixed dyadic base and over its unramified
quadratic extension. The proof adapts RootBreak and HighBase. -/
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
open ValuationTheory.DiscreteValuationField IsDiscreteValuationRing

section
variable {K L : Type} [Field K] [Field L] [Algebra K L]
    (B : CompleteDVF.{0,0} K) (T : CompleteDVF.{0,0} L)
    [B.valuation.HasExtension T.valuation]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]

local notation "A" => B.valuationSubring
local notation "O" => T.valuationSubring
local notation "𝔪" => T.maximalIdeal

variable (h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
    B.toDVF T.toDVF)
local notation "g" => valuationSubringAutOfUniqueExtension h
local notation "D" => lowerRamificationGroup h

theorem full_at_root {t : A} (ht : Irreducible t) {x : L}
    (hx : x^2 = algebraMap K L (t : K)) (hn : Module.finrank K L ≤ 2)
    {k : ℕ} (hk : 0 < k) (hd : t^k = 2) : D 2 = ⊤ := by
  obtain ⟨u,hu⟩ := integral_root B T hx
  obtain ⟨he,hf,_,hi⟩ := quadratic_index B T ht hu hn
  have htwo : (2:O) ∈ 𝔪^2 := Ideal.pow_le_pow_right (show 2 ≤ 2*k by omega)
    (by
      have hpow : u^(2*k) = 2 := by rw [pow_mul,hu,← map_pow,hd,map_ofNat]
      rw [← hpow]
      exact Ideal.pow_mem_pow (show u ∈ 𝔪 by
        rw [show 𝔪 = _ from hi.maximalIdeal_eq,Ideal.mem_span_singleton]) _)
  apply top_unique
  intro σ _
  have hs : (g σ u)^2 = u^2 := by rw [← map_pow,hu,fixed_integer]
  have hfix : g σ u-u ∈ 𝔪^3 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hh|hh
    · rw [hh,sub_self]; exact Ideal.zero_mem _
    rw [hh,show -u-u = -(2*u) by ring,show (3:ℕ) = 2+1 from rfl,pow_succ]
    apply (𝔪^2 * 𝔪).neg_mem
    exact Ideal.mul_mem_mul htwo (show u ∈ 𝔪 by
      rw [show 𝔪 = _ from hi.maximalIdeal_eq,Ideal.mem_span_singleton])
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,mem_lowerRamificationGroup_nat_iff]
  exact fixed_digits B T h σ hf hi hfix 3 le_rfl

end

variable (q : ℕ) (P : Type) [Group P] (z : ℝ)

def AtRoot (k : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K],
    Nat.card (localCompleteDVF K).residueField = q →
    ∀ π : (localCompleteDVF K).valuationSubring, Irreducible π → π^k = 2 → Realized K P z

theorem halve (hz : 0 ≤ z) (hs : z < 2) {k : ℕ} (hk : 0 < k)
    (h : AtRoot q P z (2*k)) : AtRoot q P z k := by
  intro K _ _ _ _ _ hq t ht hd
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
  have hcard : Nat.card T.residueField = q :=
    (Nat.card_congr (Equiv.ofBijective _ (residue_onto B T hf'))).symm.trans hq
  have hu' : u^(2*k) = 2 := by rw [pow_mul,hu,← map_pow,hd,map_ofNat]
  refine descend K L hz hs ?_ (h L hcard u hi hu')
  let U := chosenLocalExtensionCompleteDVF K L
  let huq : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      B.toDVF U.toDVF := chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension K L
  exact full_upper B U huq (full_at_root B U huq ht hx hn hk hd)

theorem from_four (hz : 0 ≤ z) (hs : z < 2) (h : AtRoot q P z 4) :
    AtRoot q P z 1 :=
  halve q P z hz hs (by decide) (halve q P z hz hs (by decide) h)

theorem from_eight (hz : 0 ≤ z) (hs : z < 2) (h : AtRoot q P z 8) :
    AtRoot q P z 1 :=
  from_four q P z hz hs (halve q P z hz hs (by decide) h)

theorem over_unramified (hz : 0 ≤ z) (hs : z < 2) (h : AtRoot q P z 8)
    (K : Type) [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (hq : Nat.card (localCompleteDVF K).residueField = q)
    (hu : Irreducible (2 : (localCompleteDVF K).valuationSubring)) : Realized K P z :=
  from_eight q P z hz hs h K hq _ hu (pow_one _)

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
