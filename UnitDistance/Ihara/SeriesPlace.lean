module

public import UnitDistance.Ihara.SplitPoints
public import UnitDistance.Ihara.CubicSeries

@[expose] public section

/-!
# Laurent series models of the places at infinity

A pole in a discrete value group clears every denominator. At a rational
slot the constant coefficient induces the evaluation on the reciprocal
chart.
-/
namespace UnitDistance.Ihara
open LaurentSeries PowerSeries WithZero Filter
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace Curve.Place
variable {K : Type} [Field K] {v : Place K} {t : K}

theorem pole_of_grid {u : v.Γ} (hu : 1 < u) (hg : ∀ y, Local.OnGrid v.ν u y)
    (ht : 1 < v.ν (v.loc t)) : v.Pole t := by
  have hn : v.ν (v.loc t) ≠ 0 := (zero_lt_one.trans ht).ne'
  have hmn : u ≤ v.ν (v.loc t) := by
    obtain ⟨i,hi⟩ := hg _ (v.ν.ne_zero_iff.mp hn)
    rw [hi] at ht ⊢
    have h0 : (0:ℤ) < i := by
      apply (zpow_right_strictMono₀ hu).lt_iff_lt.mp
      simpa using ht
    simpa only [zpow_one] using
      (zpow_right_strictMono₀ hu).monotone (show (1:ℤ) ≤ i by omega)
  refine ⟨ht,?_⟩
  intro y
  by_cases hy : y = 0
  · simp [hy]
  obtain ⟨m,hm⟩ := hg y hy
  filter_upwards [eventually_ge_atTop m.toNat] with n h
  have hv : v.ν y ≤ v.ν (v.loc t)^n := by
    rw [hm]
    have h' := (zpow_right_strictMono₀ hu).monotone (show m ≤ (n:ℤ) by omega)
    rw [zpow_natCast] at h'
    exact h'.trans (pow_le_pow_left₀ zero_le hmn n)
  rw [map_mul,map_pow,map_inv₀,map_inv₀,inv_pow]
  exact (inv_mul_le_iff₀ (pow_pos (zero_lt_one.trans ht) n)).mpr (by rwa [mul_one])

end Curve.Place

namespace Series
open Curve
variable {K k : Type} [Field K] [Field k] [CharP k 2]

def place (e : K →+* k⸨X⸩) : Place K where
  L := k⸨X⸩
  Γ := ℤᵐ⁰
  ν := val k
  loc := e

theorem pole {e : K →+* k⸨X⸩} {t : K} (h : 1 < val k (e t)) : (place e).Pole t := by
  have hu : (1:ℤᵐ⁰) < exp (1:ℤ) := by simp
  apply Place.pole_of_grid (u:=exp (1:ℤ)) hu _ h
  intro z hz
  change ∃ m : ℤ, val k z = (exp (1:ℤ))^m
  refine ⟨log (val k z),?_⟩
  rw [← exp_zsmul,smul_eq_mul,mul_one,exp_log ((val k).ne_zero_iff.mpr hz)]

def includeWhole (e : K →+* k⸨X⸩) : k⟦X⟧ →+* (place e).whole :=
  (inc k).codRestrict _ (fun z => integral z)

def wholeEquiv (e : K →+* k⸨X⸩) : k⟦X⟧ ≃+* (place e).whole :=
  RingEquiv.ofBijective (includeWhole e) (by
    constructor
    · intro x y he
      exact inc_inj (congrArg Subtype.val he)
    · intro z
      obtain ⟨x,hx⟩ := (integral_iff _).mp z.property
      exact ⟨x,Subtype.ext hx⟩)

def rational (e : K →+* F⸨X⸩) : (place e).Rational where
  res := constantCoeff.comp (wholeEquiv e).symm.toRingHom
  small := by
    intro x hx
    obtain ⟨y,rfl⟩ := (wholeEquiv e).surjective x
    change constantCoeff ((wholeEquiv e).symm (wholeEquiv e y)) = 0
    rw [RingEquiv.symm_apply_apply]
    exact (small_iff y).mp hx

end Series

namespace Curve.Place
open Growth Module

/-- A finite stage consists of actual marked local fields and one numerical
profile from the quadratic induction. The principal map has finite cokernel,
and the local test on the overlap detects the reciprocal integral closure. -/
structure Stage where
  K : Type
  [field : Field K]
  [base : Algebra F K]
  t : K
  transc : Transcendental F t
  finite : FiniteDimensional (IntermediateField.adjoin F ({t} : Set K)) K
  sep : Algebra.IsSeparable (IntermediateField.adjoin F ({t} : Set K)) K
  I : Type
  [slots : Finite I]
  P : I → Place K
  poles : ∀ i, (P i).Pole t
  other_chart : ∀ z ∈ overlap t, (∀ i, (P i).ν ((P i).loc z) ≤ 1) → z ∈ other t
  finite_parts : FiniteDimensional F (Space P ⧸ (affine t).map (read P))
  degree : ℕ
  positive : 0 < degree
  split : Fin (96*degree) ↪ I
  points : ∀ a, (P (split a)).Rational
  profile : Profile
  cap : Capped profile
  layers : Layer degree (finrank F (Space P ⧸ (affine t).map (read P))) profile

attribute [instance] Stage.field Stage.base Stage.slots

theorem ihara_of_stages (h : ∀ m, ∃ s : Stage, m ≤ s.degree) :
    ((target : ℝ) : EReal) ≤ Curve.ihara := by
  apply ihara_of_covers
  intro m
  obtain ⟨s,hs⟩ := h m
  have hn : 0 < 96*s.degree := Nat.mul_pos (by decide) s.positive
  exact ⟨s.degree,_,s.profile,hs,s.layers,s.cap,s.K,s.field,s.base,s.t,
    witness s.poles s.other_chart s.finite_parts s.transc s.finite s.sep hn s.split s.points rfl⟩

end Curve.Place
end
end UnitDistance.Ihara
