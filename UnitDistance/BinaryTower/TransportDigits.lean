module

public import UnitDistance.BinaryTower.TransportInertia
public import UnitDistance.BinaryTower.ScaleOrder

@[expose] public section

/-! Read a single Artin–Schreier character through a truncated comparison.

The input map need only preserve the parameter and the action up to
twice the order of the parameter in the final valuation ring. A
coefficient lift correct modulo the parameter suffices. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

open IsDiscreteValuationRing

variable {S R : Type} [CommRing S] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

structure Jump (γ : S ≃+* S) (t a x y : S) : Prop where
  equation : y^2 + t*y + t*a = 0
  action : γ y - y = t*x

theorem low_dvd {m e : ℕ} {π x : R} (hp : addVal R π = e) (hm : 2*e ≤ m)
    (hx : red m x = 0) : π^2 ∣ x := by
  rw [← addVal_le_iff_dvd,addVal_pow,hp,nsmul_eq_mul]
  exact le_trans (by exact_mod_cast hm : (2:ℕ∞)*e ≤ (m:ℕ∞)) ((red_ord m x).mp hx)

variable {γ : S ≃+* S} {t a x y : S}
  {m e : ℕ} {π b b' δ : R} (φ : S →+* CutRing R m) (σ : R ≃+* R)

theorem lift_jump (hp : addVal R π = e) (hm : 2*e ≤ m)
    (ht : φ t = red m π) (ha : φ a = red m b') (hb : π ∣ b'-b)
    (hx : φ x = red m δ) (hφ : ∀ z, through m σ (φ z) = φ (γ z))
    (j : Jump γ t a x y) :
    ∃ w : R, π^2 ∣ w^2+π*w+π*b ∧ π^2 ∣ σ w-w-π*δ := by
  obtain ⟨w,hw⟩ := red_surj m (φ y)
  have he : π^2 ∣ w^2+π*w+π*b' := by
    apply low_dvd hp hm
    rw [map_add,map_add,map_pow,map_mul,map_mul,hw,← ht,← ha,
      ← map_pow,← map_mul,← map_mul,← map_add,← map_add,j.equation,map_zero]
  obtain ⟨v,hv⟩ := he
  obtain ⟨k,hk⟩ := hb
  refine ⟨w,⟨v-k,?_⟩,?_⟩
  · linear_combination hv - π*hk
  · apply low_dvd hp hm
    rw [map_sub,map_sub,map_mul,← through_red,hw,hφ,← ht,← hx,← map_sub,j.action,map_mul,
      sub_self]

/-- The true mixed-characteristic square root may lie in a further
extension. Only the approximating root is lifted from the truncation. -/
theorem transfer_sign {R' k : Type} [CommRing R'] [IsDomain R']
    [IsDiscreteValuationRing R'] [Field k] (ι : R →+* R') (τ : R' ≃+* R') (res : R' →+* k)
    (hp : addVal R π = e) (hm : 2*e ≤ m)
    (ht : φ t = red m π) (ha : φ a = red m b') (hb : π ∣ b'-b)
    (hx : φ x = red m δ) (hφ : ∀ z, through m σ (φ z) = φ (γ z))
    (j : Jump γ t a x y)
    (he : ∀ z, τ (ι z) = ι (σ z)) (hτ : ∀ z, res (τ z) = res z)
    (hne : (2:R') ≠ 0) (hπ : res (ι π) = 0)
    {d A u c : R} {r : R'} (q : Expansion π d A b u c)
    (hd : σ d = d) (hu : σ u = u) (hA : σ A = A)
    (hr : r^2 = 1+2*ι A) : τ r = r ↔ res (ι δ) = 0 := by
  obtain ⟨w,hw,hδ⟩ := lift_jump φ σ hp hm ht ha hb hx hφ j
  have h2 : res 2 = 0 := by
    rw [← map_ofNat ι 2,← q.double,map_mul,map_mul,hπ,zero_mul]
  refine unit_sign τ res hτ h2 hne (q.map ι) hπ (by rw [he,hd])
    (by rw [he,hu]) (by rw [he,hA]) hr (w:=ι w) ?_ ?_
  · simpa only [map_pow,map_add,map_mul] using map_dvd ι hw
  · rw [he]
    simpa only [map_pow,map_sub,map_mul] using map_dvd ι hδ

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
