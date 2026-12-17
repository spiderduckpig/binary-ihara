module

public import UnitDistance.Ihara.Cubic
public import Mathlib.Data.Finset.Max
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section

/-!
# The lower degree bound without Artin–Schreier independence

In a linear relation between the first 32 powers of the last generator,
the nonzero terms have different values. Their exponents modulo 32 are
their respective indices, even when the rational coefficients have poles.
-/
namespace UnitDistance.Ihara.Seed
open Finset Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {K Γ : Type} [Field K] [Algebra k K] [LinearOrderedCommGroupWithZero Γ]
variable {x : K} {ν : Valuation K Γ}

theorem independent_of_distinct_values {ι : Type} [Fintype ι] [Nonempty ι]
    {F : Type} [Field F] [Algebra F K] (ν : Valuation K Γ) (y : ι → K)
    (hpos : ∀ i (c : F), c ≠ 0 → 0 < ν (c • y i))
    (hdist : ∀ i j (b c : F), b ≠ 0 → c ≠ 0 →
      ν (b • y i) = ν (c • y j) → i = j) : LinearIndependent F y := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  by_contra hi
  let term (j : ι) := g j • y j
  obtain ⟨j,hj,hmax⟩ := univ.exists_max_image (fun r => ν (term r)) univ_nonempty
  have hp : 0 < ν (term j) := (hpos i (g i) hi).trans_le (hmax i (mem_univ _))
  have hj0 : g j ≠ 0 := by
    intro h
    simp [term,h] at hp
  have hs : ν (∑ r, term r) = ν (term j) := by
    refine ν.map_sum_eq_of_lt hj ?_
    intro r hr
    obtain ⟨hr',hrj⟩ := mem_sdiff.mp hr
    refine lt_of_le_of_ne (hmax r hr') ?_
    intro he
    have hr0 : g r ≠ 0 := by
      intro h
      have h': 0 < ν (term r) := hp.trans_eq he.symm
      simp [term,h] at h'
    exact hrj (mem_singleton.mpr (hdist r j _ _ hr0 hj0 he))
  have hzero : ∑ r, term r = 0 := hg
  rw [hzero,map_zero] at hs
  exact hp.ne hs

namespace Roots
variable [CharP K 2] {a : Roots x}

theorem Orders.term_value (h : Orders a ν) (hx : ν x ≤ 1) (hd : ν (D x) < 1)
    (i : Fin 32) (b : rational x) (hb : b ≠ 0) :
    ∃ n : ℤ, ν (b • (a.s^i.val)) = (ν a.s) ^ ((32:ℤ)*n+i.val) := by
  obtain ⟨n,hn⟩ := rational_value hx hd a.hd b hb
  refine ⟨n,?_⟩
  change ν ((b:K) * a.s^i.val) = _
  have h32 : (ν a.s)^(32:ℤ) = ν (D x) := by
    simpa using (show (ν a.s)^((32:ℕ):ℤ) = ν (D x) by rw [zpow_natCast,h.power])
  rw [map_mul,map_pow,hn,zpow_add₀ h.s.pos.ne',zpow_mul,h32,zpow_natCast]

theorem Orders.independent (h : Orders a ν) (hx : ν x ≤ 1) (hd : ν (D x) < 1) :
    LinearIndependent (rational x) (fun i : Fin 32 => a.s^i.val) := by
  apply independent_of_distinct_values ν
  · intro i b hb
    obtain ⟨n,hn⟩ := h.term_value hx hd i b hb
    rw [hn]
    exact zpow_pos h.s.pos _
  · intro i j b c hb hc he
    obtain ⟨m,hm⟩ := h.term_value hx hd i b hb
    obtain ⟨n,hn⟩ := h.term_value hx hd j c hc
    have hmn := (zpow_right_strictAnti₀ h.s.pos h.s.small).injective
      (hm.symm.trans (he.trans hn))
    apply Fin.ext
    omega

theorem independent (a : Roots x) (ht : Transcendental k x) :
    LinearIndependent (rational x) (fun i : Fin 32 => a.s^i.val) := by
  obtain ⟨W,hx,hd⟩ := exists_cubic_place ht
  exact (a.orders hx hd).independent hx hd

theorem degree_lower (a : Roots x) (ht : Transcendental k x)
    (L : IntermediateField (rational x) K) [FiniteDimensional (rational x) L]
    (hL : a.s ∈ L) : 32 ≤ finrank (rational x) L := by
  let z : L := ⟨a.s,hL⟩
  have h : LinearIndependent (rational x) (fun i : Fin 32 => z^i.val) := by
    apply LinearIndependent.of_comp L.val.toLinearMap
    simp only [Function.comp_def,AlgHom.toLinearMap_apply,map_pow]
    exact a.independent ht
  simpa using h.fintype_card_le_finrank

end Roots
end
end UnitDistance.Ihara.Seed
