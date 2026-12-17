module

public import UnitDistance.BinaryTower.CutRing

@[expose] public section

/-! A map between truncated valuation rings preserving a parameter
forces the target ramification index to be a positive multiple of
the source index and induces an embedding of residue fields. -/
namespace UnitDistance.BinaryTower.Ramification.Compare
open ValuationTheory IsDiscreteValuationRing IsLocalRing Finset
set_option autoImplicit false
set_option maxHeartbeats 1090000
noncomputable section

variable {S R : Type} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {m e d : ℕ} (φ : S →+* CutRing R m)

def MapsTime (e d : ℕ) : Prop :=
  ∃ t : S, ∃ p : R, addVal S t = e ∧ addVal R p = d ∧ φ t = red m p

theorem red_fixed {a : S} {p : R} {n : ℕ} (hn : n ≤ m) (he : φ a = red m p)
    {b : S} (hab : Associated a b) :
    dropTo hn (φ b) = 0 ↔ red n p = 0 := by
  have hh := (Associated.map ((dropTo hn).comp φ) hab.symm).eq_zero_iff
  simpa only [RingHom.comp_apply,he,drop_red] using hh

theorem scaled_time (h : MapsTime φ e d) (hd : d < m)
    {w : S} (hw : Irreducible w) {u : R} (hu : φ w = red m u) :
    addVal R (u^e) = d := by
  obtain ⟨t,p,ht,hp,hv⟩ := h
  have ha := (addVal_eq_iff_associated t (w^e)).mp (ht.trans (hw.addVal_pow e).symm)
  have hh (n : ℕ) (hn : n ≤ m) : (n:ℕ∞) ≤ addVal R (u^e) ↔ n ≤ d := by
    have hl := red_fixed φ hn hv ha
    rw [map_pow,hu,← map_pow,drop_red,red_ord,red_ord,hp,ENat.natCast_le_natCast] at hl
    exact hl
  apply le_antisymm _ ((hh d hd.le).mpr le_rfl)
  have hn := not_le.mp (mt (hh (d+1) hd).mp (Nat.not_succ_le_self d))
  obtain ⟨i,hi⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hn)
  rw [← hi,ENat.natCast_lt_natCast] at hn
  rw [← hi,ENat.natCast_le_natCast]
  omega

theorem scaled_index (h : MapsTime φ e d) (he : 0 < e) (hd : 0 < d) (hm : d < m)
    {w : S} (hw : Irreducible w) {u : R} (hu : φ w = red m u) :
    ∃ k : ℕ, addVal R u = k ∧ 0 < k ∧ e*k = d := by
  have hv := scaled_time φ h hm hw hu
  have hne : u ≠ 0 := by
    intro hz
    rw [hz,zero_pow he.ne',addVal_zero] at hv
    exact ENat.natCast_ne_top _ hv.symm
  obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp (mt addVal_eq_top_iff.mp hne)
  rw [addVal_pow,← hk,nsmul_eq_mul] at hv
  have heq : e*k = d := by exact_mod_cast hv
  exact ⟨k,hk.symm,Nat.pos_of_mul_pos_left (heq.symm ▸ hd),heq⟩

theorem le_index (h : MapsTime φ e d) (he : 0 < e) (hd : 0 < d) (hm : d < m) : e ≤ d := by
  obtain ⟨w,hw⟩ := exists_irreducible S
  obtain ⟨u,hu⟩ := red_surj _ (φ w)
  obtain ⟨k,_,hk,rfl⟩ := scaled_index φ h he hd hm hw hu.symm
  exact Nat.le_mul_of_pos_right _ hk

def toResidue (h : 1 ≤ m) : CutRing R m →+* ResidueField R :=
  Ideal.Quotient.lift _ (residue R) (fun x hx => (residue_eq_zero_iff _).mpr
    (by simpa using (Ideal.pow_le_pow_right h hx : x ∈ (IsLocalRing.maximalIdeal R)^1)))

theorem residue_lift (h : MapsTime φ e d) (he : 0 < e) (hd : 0 < d) (hm : d < m) :
    Nonempty (ResidueField S →+* ResidueField R) := by
  obtain ⟨w,hw⟩ := exists_irreducible S
  obtain ⟨u,hu⟩ := red_surj _ (φ w)
  obtain ⟨k,hk,hp,_⟩ := scaled_index φ h he hd hm hw hu.symm
  let f := (toResidue (hd.trans hm)).comp φ
  have hwu : f w = 0 := by
    rw [RingHom.comp_apply,←hu]
    change residue R u = 0
    rw [residue_eq_zero_iff,← pow_one (IsLocalRing.maximalIdeal R),
      mem_maximalIdeal_pow_iff_addVal_ge,hk]
    exact_mod_cast hp
  refine ⟨Ideal.Quotient.lift _ f ?_⟩
  intro a ha
  rw [hw.maximalIdeal_eq,Ideal.mem_span_singleton] at ha
  obtain ⟨b,rfl⟩ := ha
  rw [map_mul,hwu,zero_mul]

theorem preserves_digits (h : MapsTime φ e e) (he : 0 < e) (hm : e < m)
    {n : ℕ} (hn : n ≤ m) (x : S) :
    dropTo hn (φ x) = 0 ↔ red n x = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨w,hw⟩ := exists_irreducible S
  obtain ⟨u,hu⟩ := red_surj _ (φ w)
  obtain ⟨k,hk,_,ha⟩ := scaled_index φ h he he hm hw hu.symm
  have h1 : k = 1 := Nat.eq_of_mul_eq_mul_left he (by rw [ha,mul_one])
  have hi : Irreducible u := order_one (by rw [hk,h1,Nat.cast_one])
  obtain ⟨j,hj⟩ := ENat.ne_top_iff_exists.mp (mt addVal_eq_top_iff.mp hx)
  have has := (addVal_eq_iff_associated (w^j) x).mp ((hw.addVal_pow _).trans hj)
  rw [red_fixed φ hn (show φ (w^j) = red m (u^j) by rw [map_pow,← hu,map_pow]) has,
    red_ord,hi.addVal_pow,red_ord,← hj]

end
end UnitDistance.BinaryTower.Ramification.Compare
