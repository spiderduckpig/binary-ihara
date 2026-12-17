module

public import UnitDistance.Ihara.Line
public import UnitDistance.Ihara.RationalReduction

@[expose] public section

/-!
# Valuations at the poles of the auxiliary parameter

For a finite place the pole test is divisibility of the reduced
denominator by the specified prime. At infinity it is the degree
comparison. Both tests hold for arbitrary value groups.
-/
namespace UnitDistance.Ihara.Line
open Seed Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

abbrev Face := Option Prime

variable {A K Γ Δ : Type} [Field A] [Algebra k A] [Field K] [Algebra k K]
  [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Δ]

def Above (ν : Valuation K Γ) (x : K) : Face → Prop
  | none => 1 < ν x
  | some i => ν x ≤ 1 ∧ ν (aeval x (poly i)) < 1

variable {ν : Valuation K Γ} {x : K} {i : Prime} {j : Face}

theorem Above.large (h : Above ν x j) (ht : Transcendental k x) :
    1 < ν (coord x) := by
  cases j with
  | none => rwa [infinity (show 1 < ν x from h)]
  | some i => exact at_prime ht h.1 i h.2

theorem exists_above (h : 1 < ν (coord x)) : ∃ j, Above ν x j := by
  rcases le_or_gt (ν x) 1 with hx|hx
  · by_contra hn
    have hm (i : Prime) : ν (aeval x (poly i)) = 1 :=
      le_antisymm (aeval_bound hx _) (le_of_not_gt fun he => hn ⟨some i,hx,he⟩)
    have hq : ν (aeval x Q) = 1 := by simp [Q,map_prod,hm]
    apply h.not_ge
    apply ν.map_add_le hx
    rw [map_pow,map_inv₀,hq,inv_one,one_pow]
  · exact ⟨none,hx⟩

theorem coprime_unit (hx : ν x ≤ 1) {a b : k[X]} (h : IsCoprime a b)
    (ha : ν (aeval x a) < 1) : ν (aeval x b) = 1 := by
  obtain ⟨u,v,he⟩ := h
  refine le_antisymm (aeval_bound hx _) (le_of_not_gt ?_)
  intro hb
  have hs : ν (aeval x (u*a+v*b)) < 1 := by
    rw [map_add,map_mul (aeval x),map_mul (aeval x)]
    apply ν.map_add_lt
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (aeval_bound hx _)).trans_lt ha
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (aeval_bound hx _)).trans_lt hb
  rw [he,map_one,map_one] at hs
  exact lt_irrefl _ hs

theorem Above.unit (h : Above ν x (some i)) {b : k[X]} (hb : ¬ poly i ∣ b) :
    ν (aeval x b) = 1 :=
  coprime_unit h.1 (((irreducible i).isCoprime_or_dvd b).resolve_right hb) h.2

theorem Above.other (h : Above ν x (some i)) {j : Prime} (hj : i ≠ j) :
    ν (aeval x (poly j)) = 1 := coprime_unit h.1 (coprime hj) h.2

theorem Above.small (h : Above ν x (some i)) {b : k[X]} (hb : poly i ∣ b) :
    ν (aeval x b) < 1 := by
  obtain ⟨c,rfl⟩ := hb
  rw [map_mul,map_mul]
  exact (mul_le_of_le_one_right zero_le (aeval_bound h.1 _)).trans_lt h.2

theorem Above.test (h : Above ν x (some i)) (ht : Transcendental k x)
    {a b : k[X]} (hb : b ≠ 0) (hab : IsCoprime a b) :
    ν (aeval x a / aeval x b) ≤ 1 ↔ ¬ poly i ∣ b := by
  rw [map_div₀,div_le_one₀ (ν.pos_iff.mpr (nonzero ht hb))]
  constructor
  · intro he hd
    have hm := h.small hd
    exact hm.not_ge ((coprime_unit h.1 hab.symm hm) ▸ he)
  · intro hd
    rw [h.unit hd]
    exact aeval_bound h.1 _

theorem infinity_test (h : 1 < ν x) (ht : Transcendental k x)
    {a b : k[X]} (ha : a ≠ 0) (hb : b ≠ 0) :
    ν (aeval x a / aeval x b) ≤ 1 ↔ a.natDegree ≤ b.natDegree := by
  rw [map_div₀,div_le_one₀ (ν.pos_iff.mpr (nonzero ht hb)),high_aeval h ha,high_aeval h hb]
  exact (pow_right_strictMono₀ h).le_iff_le

theorem Above.agree {μ : Valuation A Δ} {t : A}
    (h : Above ν x j) (ht : Transcendental k x) (g : Above μ t j)
    (hv : Transcendental k t) {a b : k[X]} (hb : b ≠ 0) (hab : IsCoprime a b) :
    ν (aeval x a / aeval x b) ≤ 1 ↔ μ (aeval t a / aeval t b) ≤ 1 := by
  cases j with
  | some i => rw [h.test ht hb hab,g.test hv hb hab]
  | none =>
    by_cases ha : a = 0
    · simp [ha]
    exact (infinity_test h ht ha hb).trans (infinity_test g hv ha hb).symm

end
end UnitDistance.Ihara.Line
