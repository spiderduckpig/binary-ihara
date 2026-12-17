module

public import UnitDistance.BinaryTower.TransportEquation

@[expose] public section

/-! Inertia sees a unit character at precision two.

An approximate square root with error divisible by 4 differs from any
true square root by a multiple of 2. On inertia, that multiple changes
by an element of the maximal ideal. This is enough to identify the
sign, including the case of a possible unramified twist. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

open IsDiscreteValuationRing

variable {R k : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field k]

theorem near_root {s r : R} (herr : (2:R)^2 ∣ s^2-r^2) : (2:R) ∣ s-r := by
  rcases le_total (addVal R 2) (addVal R (s-r)) with h|h
  · exact addVal_le_iff_dvd.mp h
  obtain ⟨z,hz⟩ := addVal_le_iff_dvd.mp h
  obtain ⟨c,hc⟩ := herr
  by_cases he : s-r = 0
  · rw [he]
    exact dvd_zero _
  refine ⟨z*c-r,mul_left_cancel₀ he ?_⟩
  linear_combination hc + 2*c*hz

variable (σ : R ≃+* R) (res : R →+* k)
  (hσ : ∀ x, res (σ x) = res x) (h2 : res 2 = 0) (hne : (2:R) ≠ 0)

include hσ h2 hne

theorem sign_of_near {s r A δ : R} (hr : r^2 = 1+2*A)
    (hfix : σ A = A) (hs : (2:R)^2 ∣ s^2-(1+2*A))
    (hd : σ s - s = 2*δ) : σ r = r ↔ res δ = 0 := by
  rw [← hr] at hs
  obtain ⟨z,hz⟩ := near_root hs
  have hsz := congrArg σ hz
  rw [map_sub,map_mul,map_ofNat] at hsz
  have eq : σ r - r = 2*(δ + z - σ z) := by
    linear_combination hd + hz - hsz
  have hm : res (δ + z - σ z) = res δ := by rw [map_sub,map_add,hσ,add_sub_cancel_right]
  constructor
  · intro h
    rw [h,sub_self] at eq
    exact hm.symm.trans (by rw [(mul_eq_zero.mp eq.symm).resolve_left hne,map_zero])
  intro hδ
  have he : (σ r)^2 = r^2 := by rw [← map_pow,hr,map_add,map_one,map_mul,map_ofNat,hfix]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
  · exact he
  have hv : -(res r) = 0 := by
    have e : -r = δ + z - σ z := by
      apply mul_left_cancel₀ hne
      rw [← eq,he]
      ring
    rw [← map_neg,e,hm,hδ]
  have hh := congrArg res hr
  rw [map_pow,neg_eq_zero.mp hv,map_add,map_one,map_mul,h2] at hh
  exact (by simpa using hh : False).elim

theorem regular_sign {r A : R} (hr : r^2 = 1+2*(2*A)) (hA : σ A = A) : σ r = r := by
  refine (sign_of_near σ res hσ h2 hne (s:=1) (δ:=0) hr (by rw [map_mul,map_ofNat,hA])
    ⟨-A,by ring⟩ (by rw [map_one]; ring)).mpr (map_zero _)

theorem unit_sign {π d A b u c r w δ : R} (h : Expansion π d A b u c)
    (hπ : res π = 0) (hd : σ d = d) (hu : σ u = u) (hA : σ A = A)
    (hr : r^2 = 1+2*A) (hw : π^2 ∣ w^2+π*w+π*b)
    (hδ : π^2 ∣ σ w-w-π*δ) : σ r = r ↔ res δ = 0 := by
  obtain ⟨e,he⟩ := hδ
  have ht : σ (u+d*w) - (u+d*w) = 2*(δ+π*e) := by
    rw [map_add,map_mul,hd,hu,← h.double]
    linear_combination d*he
  rw [sign_of_near σ res hσ h2 hne hr hA (h.lift_error hw) ht,map_add,map_mul,hπ,
    zero_mul,add_zero]

omit hσ h2 hne in
theorem sign_odd {x u : R} (hu : u ≠ 0) (hfix : σ u = u) (m : ℕ) :
    σ (x*u^m) = x*u^m ↔ σ x = x := by
  rw [map_mul,map_pow,hfix,mul_left_inj' (pow_ne_zero m hu)]


end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
