module

public import UnitDistance.Ihara.Six.Point
public import UnitDistance.Ihara.LineSupport
public import UnitDistance.Ihara.NormalizationMap

@[expose] public section

/-!
# A separating coordinate with prescribed pole support

Work over the fixed rational field. The product Q includes each finite
prime once. The square in t = x+Q⁻² keeps the derivative equal to one.
-/
namespace UnitDistance.Ihara.Six
open Seed Curve Series LaurentSeries Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

structure Support (A : Type) [Fintype A] where
  pt : A → Point
  distinct : Function.Injective (fun i => (pt i).poly)

namespace Support
variable {A : Type} [Fintype A] (s : Support A)

abbrev p (i : A) := (s.pt i).poly

theorem coprime {i j : A} (h : i ≠ j) : IsCoprime (s.p i) (s.p j) := by
  rcases (s.pt i).irreducible.isCoprime_or_dvd (s.p j) with hc|hd
  · exact hc
  exact (h (s.distinct (eq_of_monic_of_associated (s.pt i).monic (s.pt j).monic
    (((s.pt i).irreducible.prime.dvd_prime_iff_associated (s.pt j).irreducible.prime).mp hd)))).elim

def Q : k[X] := ∏ i, s.p i

theorem Q_ne : s.Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (s.pt i).irreducible.ne_zero
theorem divides (i : A) : s.p i ∣ s.Q := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

def t : F₀ := indet + (aeval indet s.Q)⁻¹ ^ 2

theorem separable : IsSeparable (Seed.rational s.t) indet := by
  let L := Seed.rational s.t
  let y := gen s.t
  let f := s.Q.map (algebraMap k L)
  let g := (X - C y)*f^2 - 1
  have hd : derivative g = f^2 := by
    have hf : derivative (f^2) = 0 := by
      rw [pow_two,derivative_mul,mul_comm (derivative f)]
      exact Code.twice _
    simp [g,hf]
  have hg : g.Separable := by
    rw [separable_def',hd]
    exact ⟨-1,X-C y,by unfold g; ring⟩
  have hq : aeval indet f = aeval indet s.Q := (aeval_eq_aeval_map
    (IsScalarTower.algebraMap_eq k L F₀).symm s.Q indet).symm
  have hy : algebraMap L F₀ y = s.t := rfl
  have hz : aeval indet g = 0 := by
    unfold g
    rw [map_sub,map_mul,map_sub,map_pow,aeval_X,aeval_C,map_one,hq,hy,t]
    have hne := Line.nonzero trans s.Q_ne
    field_simp
    <;> linear_combination -(Code.twice (1:F₀))
  exact hg.of_dvd (minpoly.dvd L indet hz)

theorem separating : Line.Separating s.t := by
  obtain ⟨hf,hs⟩ := Line.enlarge_base F₀ (Seed.rational indet) (fun a => generates a)
  exact Line.Separating.change ⟨trans,hf,hs⟩ _ s.separable

def slot : Option A → Slot F₀
  | none => Point.infinity
  | some i => (s.pt i).slot

abbrev ν (i : Option A) := (val (s.slot i).R).comap (s.slot i).loc

theorem finite (i : A) : s.ν (some i) indet ≤ 1 := (s.pt i).reduces.bound

theorem small (i : A) : s.ν (some i) (aeval indet (s.p i)) < 1 := by
  change val (s.pt i).R ((s.pt i).value (aeval indet (s.p i))) < 1
  rw [← aeval_algHom_apply]
  have h := (s.pt i).reduces.polynomial (s.p i)
  rw [(s.pt i).root] at h
  exact Red.small.mp h

theorem infinity : 1 < s.ν none indet := Point.infinity_large

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {μ : Valuation F₀ Γ}

theorem large (h : 1 < μ indet) : μ s.t = μ indet := by
  apply μ.map_add_eq_of_lt_left
  rw [map_pow,map_inv₀,Line.high_aeval h s.Q_ne]
  exact (pow_le_one₀ zero_le (inv_le_one_of_one_le₀ (one_le_pow₀ h.le))).trans_lt h

theorem finite_bound (h : μ s.t ≤ 1) : μ indet ≤ 1 := by
  by_contra! hx
  exact hx.not_ge ((s.large hx) ▸ h)

theorem inverse_bound (h : μ s.t ≤ 1) : μ (aeval indet s.Q)⁻¹ ≤ 1 := by
  have hs := μ.map_sub_le h (s.finite_bound h)
  rw [t,add_sub_cancel_left,map_pow] at hs
  by_contra! he
  exact hs.not_gt (one_lt_pow₀ he (by decide))

theorem at_prime (hx : μ indet ≤ 1) (i : A) (hp : μ (aeval indet (s.p i)) < 1) :
    1 < μ s.t := by
  obtain ⟨p,hp'⟩ := s.divides i
  have hq : μ (aeval indet s.Q) < 1 := by
    rw [hp',map_mul,map_mul]
    exact (mul_le_of_le_one_right zero_le (aeval_bound hx _)).trans_lt hp
  exact lt_of_not_ge fun hn => (s.inverse_bound hn).not_gt
    (by rw [map_inv₀]; exact (one_lt_inv₀ (μ.pos_iff.mpr (Line.nonzero trans s.Q_ne))).mpr hq)

theorem poles (i : Option A) : (s.slot i).P.Pole s.t := by
  apply Series.pole
  change 1 < s.ν i s.t
  cases i with
  | none => rw [s.large s.infinity]; exact s.infinity
  | some i => exact s.at_prime (s.finite i) i (s.small i)

theorem affine_poly (p : k[X]) : aeval indet p ∈ normalization {s.t} := by
  apply normalization_iff_values.mpr
  intro V ht
  exact (V.valuation_le_one_iff _).mp
    (aeval_bound (s.finite_bound ((V.valuation_le_one_iff _).mpr (ht _ rfl))) _)

theorem affine_indet : indet ∈ normalization {s.t} := by simpa using s.affine_poly X

theorem affine_inv (i : A) : (aeval indet (s.p i))⁻¹ ∈ normalization {s.t} := by
  apply normalization_iff_values.mpr
  intro V ht
  have h := (V.valuation_le_one_iff _).mpr (ht _ rfl)
  apply (V.valuation_le_one_iff _).mp
  rw [map_inv₀]
  exact inv_le_one_of_one_le₀ (le_of_not_gt fun hp => h.not_gt (s.at_prime (s.finite_bound h) i hp))

end Support

end
end UnitDistance.Ihara.Six
