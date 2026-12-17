module

public import UnitDistance.BinaryTower.TransportUnramified

@[expose] public section

/-! Residue matching for the two possible dyadic base fields.
The coefficients need only lie in the extension's constant field.
They need not lie in the smaller field of definition. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section


open IsDiscreteValuationRing IsLocalRing Polynomial
open scoped Classical

section
variable {B k : Type} [Field B] [Fintype B] [Field k]

theorem field_range (j : B →+* k) {x : k} (h : x ^ Fintype.card B = x) :
    ∃ b : B, j b = x := by
  let q := Fintype.card B
  let p : k[X] := X^q - X
  have hp : p ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero k Fintype.one_lt_card
  have hm (y : k) (hy : y^q = y) : y ∈ p.roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots hp,IsRoot.def]
    simp only [p,eval_sub,eval_pow,eval_X,hy,sub_self]
  have hs : Finset.univ.image j ⊆ p.roots.toFinset := by
    intro y hy
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
    apply hm
    rw [← map_pow,FiniteField.pow_card]
  have he : Finset.univ.image j = p.roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le hs
    rw [Finset.card_image_of_injective _ j.injective,Finset.card_univ]
    exact le_trans (Multiset.toFinset_card_le _) ((card_roots' _).trans
      (FiniteField.X_pow_card_sub_X_natDegree_eq k Fintype.one_lt_card).le)
  obtain ⟨b,_,hb⟩ := Finset.mem_image.mp (show x ∈ Finset.univ.image j by rw [he]; exact hm _ h)
  exact ⟨b,hb⟩

theorem align {F : Type} [Field F] [Fintype F] (j : B →+* k) (i : F →+* k)
    (h : Fintype.card B = Fintype.card F) :
    ∃ e : B ≃+* F, ∀ b, i (e b) = j b := by
  have hh (b : B) : ∃ a, i a = j b := by
    apply field_range
    rw [← h,← map_pow,FiniteField.pow_card]
  choose e he using hh
  let f : B →+* F :=
    { toFun := e
      map_one' := i.injective (by rw [he,map_one,map_one])
      map_zero' := i.injective (by rw [he,map_zero,map_zero])
      map_add' := fun a b => i.injective (by rw [he,map_add,map_add,he,he])
      map_mul' := fun a b => i.injective (by rw [he,map_mul,map_mul,he,he]) }
  exact ⟨RingEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨f.injective,h⟩),he⟩

end

section
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

theorem rigid {π x y : R} {n : ℕ} (hn : 0 < n) (h2 : residue R 2 = 0)
    (h : residue R x = residue R y) (hx : π ∣ x^(2^n)-x) (hy : π ∣ y^(2^n)-y) :
    π ∣ x-y := by
  let q := (2:ℕ)^n
  let s := ∑ i ∈ Finset.range q, x^i * y^(q-1-i)
  have hu : IsUnit (s-1) := by
    rw [← residue_ne_zero_iff_isUnit,map_sub,map_one]
    have he : residue R s = 0 := by
      simp only [s,map_sum,map_mul,map_pow,h,geom_sum₂_self]
      have htwo : (2 : ResidueField R) = 0 := by simpa only [map_ofNat] using h2
      rw [show q = (2:ℕ)^n from rfl,Nat.cast_pow,Nat.cast_ofNat,htwo,zero_pow hn.ne',zero_mul]
    rw [he,zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  have hd : π ∣ (s-1)*(x-y) := by
    have he : s*(x-y) = x^(2^n) - y^(2^n) := geom_sum₂_mul _ _ _
    rw [sub_mul,one_mul,he,show x^(2^n)-y^(2^n)-(x-y) =
      (x^(2^n)-x) - (y^(2^n)-y) by ring]
    exact dvd_sub hx hy
  obtain ⟨v,hv⟩ := hu.exists_left_inv
  simpa only [← mul_assoc,hv,one_mul] using dvd_mul_of_dvd_right hd v

end

section
variable {R R' S B : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    [CommRing S] [Field B] {m e : ℕ} (ι : R →+* R') (φ : S →+* CutRing R m)
    (c : B →+* S)

def constants (hm : 1 ≤ m) : B →+* ResidueField R :=
  ((toResidue hm).comp φ).comp c

theorem lift_coeff {n : ℕ} (hn : 0 < n) {π : R}
    (hp : addVal R π = e) (hm : 2*e ≤ m)
    (h2 : residue R' 2 = 0) {b : B} {w : R'}
    (hb : b^(2^n) = b) (hw : ι π ∣ w^(2^n)-w)
    (hr : ∀ x, φ (c b) = red m x → residue R' (ι x) = residue R' w) :
    ∃ x, φ (c b) = red m x ∧ ι π ∣ ι x - w := by
  obtain ⟨x,hx⟩ := red_surj m (φ (c b))
  refine ⟨x,hx.symm,rigid hn h2 (hr x hx.symm) ?_ hw⟩
  have hd : π^2 ∣ x^(2^n) - x := by
    apply low_dvd hp hm
    rw [map_sub,map_pow,hx,← map_pow,← map_pow,hb,sub_self]
  have he := map_dvd ι (dvd_trans (dvd_pow_self π (by decide : (2:ℕ) ≠ 0)) hd)
  rwa [map_sub,map_pow] at he

end

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
