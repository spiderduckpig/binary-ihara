module

public import UnitDistance.BinaryTower.TransportResidue

@[expose] public section

/-! The comparison on inertia for every unit with a known digit.
The formula uses only an identification of the residue fields. It
allows the actual square root and the unramified coefficients to sit
in a further extension of the field realizing the comparison. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section


open IsLocalRing IsDiscreteValuationRing

variable {A R R' S B : Type} [CommRing A] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    [CommRing S] [Field B] [CharP B 2]
    {m e n : ℕ} {π : R} (ι : R →+* R') (j : A →+* R')
    (φ : S →+* CutRing R m) (c : B →+* S) (ρ : A →+* B)
    (γ : S ≃+* S) (σ : R ≃+* R) (τ : R' ≃+* R')

theorem binary_lift {b : B} (h : b = 0 ∨ b = 1) :
    ∃ δ : R, φ (c b) = red m δ ∧ (residue R' (ι δ) = 0 ↔ b = 0) := by
  rcases h with rfl|rfl
  · exact ⟨0,by simp⟩
  · exact ⟨1,by simp⟩

theorem approximant {t a x y : S} {b : R'} {δ : R}
    (hp : addVal R π = e) (hm : 2*e ≤ m) (ht : φ t = red m π)
    (ha : ∃ u, φ a = red m u ∧ ι π ∣ ι u - b) (hx : φ x = red m δ)
    (hφ : ∀ z, through m σ (φ z) = φ (γ z)) (hj : Jump γ t a x y)
    (he : ∀ z, τ (ι z) = ι (σ z)) :
    ∃ W : R', (ι π)^2 ∣ W^2+ι π*W+ι π*b ∧ (ι π)^2 ∣ τ W-W-ι π*ι δ := by
  obtain ⟨u,hu,hb⟩ := ha
  obtain ⟨w,hw,hδ⟩ := lift_jump φ σ hp hm ht hu
    (show π ∣ u-u by rw [sub_self]; exact dvd_zero _) hx hφ hj
  refine ⟨ι w,?_,?_⟩
  · have h := map_dvd ι hw
    rw [map_pow,map_add,map_add,map_pow,map_mul,map_mul] at h
    obtain ⟨v,hv⟩ := h
    obtain ⟨k,hk⟩ := hb
    exact ⟨v-k,by linear_combination hv - ι π*hk⟩
  · rw [he]
    simpa only [map_pow,map_sub,map_mul] using map_dvd ι hδ

/-- A single parameter and residue identification work for every
digit. The shift by three comes from using an eighth root of two. -/
theorem character {t : S} {α : B}
    (hn : 3 ≤ n) (hf : ∀ x : B, x^(2^n) = x)
    (hs : Function.Surjective ρ) (hk : ∀ x, ρ x = 0 → (2:A) ∣ x)
    (hp : addVal R π = e) (hm : 2*e ≤ m) (ht : φ t = red m π)
    (hφ : ∀ z, through m σ (φ z) = φ (γ z))
    (hjump : ∀ b : B, ∃ y, Jump γ t (c b) (c (trace n (b*α))) y)
    (hmatch : ∀ a x, φ (c (ρ a)) = red m x → residue R' (ι x) = residue R' (j a))
    (he : ∀ z, τ (ι z) = ι (σ z)) (hτ : ∀ z, residue R' (τ z) = residue R' z)
    (hj : ∀ a, τ (j a) = j a)
    (hne : (2:R') ≠ 0) (hπ : residue R' (ι π) = 0) (hfix : τ (ι π) = ι π)
    (h8 : ι π ^ 8 = 2) {a : A} {r : R'} (hr : r^2 = 1+2*j a) :
    τ r = r ↔ trace n (ρ a * α^8) = 0 := by
  obtain ⟨w,d,hw,hd⟩ := choose_lift ρ hs hk hf a hn
  have hq := eight (a:=(j w)^4) (b:=(j w)^2) (c:=j w) (A:=j a) (e:=j d)
    (f:=(j w)^4) (g:=(j w)^2) h8
    (by rw [← pow_mul,← map_pow,← map_sub]
        exact (congrArg j hd).trans (by rw [map_mul,map_ofNat])) (by ring) (by ring)
  have h2 : residue R' 2 = 0 := by rw [← h8,map_pow,hπ]; norm_num
  have hw' : ι π ∣ j w^(2^n)-j w := by
    have h := hk (w^(2^n)-w) (by rw [map_sub,map_pow,hf,sub_self])
    rw [← map_pow,← map_sub]
    apply dvd_trans _ (map_dvd j h)
    rw [map_ofNat,← h8]
    exact dvd_pow_self _ (by decide)
  have hb := lift_coeff ι φ c (by omega : 0 < n) hp hm h2 (hf (ρ w)) hw' (hmatch w)
  obtain ⟨y,hy⟩ := hjump (ρ w)
  obtain ⟨δ,hδ,heq⟩ := binary_lift ι φ c (trace_binary (hf (ρ w*α)))
  obtain ⟨W,hW,ha⟩ := approximant ι φ γ σ τ hp hm ht hb hδ hφ hy he
  have hu := unit_sign τ (residue R') hτ h2 hne hq hπ (by rw [map_pow,hfix])
    (by simp only [map_add,map_one,map_mul,map_pow,hfix,hj]) (hj a) hr hW ha
  have hv : (ρ w*α)^(2^3) = ρ a*α^8 := by
    rw [mul_pow,hw,← pow_mul,← pow_add,Nat.sub_add_cancel hn,hf]
    rfl
  rw [hu,heq,← hv,trace_shift (hf (ρ w*α))]

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
