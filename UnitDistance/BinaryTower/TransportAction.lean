module

public import UnitDistance.BinaryTower.TransportCharacter

@[expose] public section

/-! Translate a single pole over the full residue field, even
when the equal-characteristic extension was constructed over its
unramified subfield. Inertia fixes the whole constant field. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section


open ValuationTheory.DiscreteValuationField IsLocalRing

section
variable {R S k B : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field k] [CommRing S] [Field B] [Fintype B]
    {m : ℕ} (φ : S →+* CutRing R m) (γ : S ≃+* S) (σ : R ≃+* R)

theorem residue_action (hm : 1 ≤ m)
    (hφ : ∀ z, through m σ (φ z) = φ (γ z))
    (hσ : ∀ z, residue R (σ z) = residue R z) (x : S) :
    toResidue hm (φ (γ x)) = toResidue hm (φ x) := by
  obtain ⟨y,hy⟩ := red_surj m (φ x)
  rw [← hφ,← hy,through_red]
  exact hσ y

theorem fixed_constants [IsDomain S] (c : B →+* S) (g : S →+* k)
    (hg : ∀ x, g (γ x) = g x) (b : B) : γ (c b) = c b := by
  let j := algebraMap S (FractionRing S)
  have hj : Function.Injective j := IsFractionRing.injective S _
  have hh : j (γ (c b)) ^ Fintype.card B = j (γ (c b)) := by
    rw [← map_pow,← map_pow,← map_pow,FiniteField.pow_card]
  obtain ⟨a,ha⟩ := field_range (j.comp c) hh
  have he : c a = γ (c b) := hj ha
  have hab : a = b := (g.comp c).injective (by rw [RingHom.comp_apply,RingHom.comp_apply,he,hg])
  rwa [hab,eq_comm] at he

end

section
variable {E B : Type} [Field E] [Field B] [Fintype B] [CharP E 2]
    (T : CompleteDVF.{0,0} E) {n : ℕ} (hB : Fintype.card B = 2^n)
local notation "O" => T.valuationSubring

include hB in
theorem translate (c : B →+* O) (Γ : E ≃+* E)
    {t : O} {Y : E} (hY : (t:E) * (Y^(2^n) + Y) = 1) (ht : Γ (t:E) = (t:E)) :
    ∃ α : B, Γ Y = Y + (c α:E) := by
  have ht' : (t:E) ≠ 0 := left_ne_zero_of_mul_eq_one hY
  have he := congrArg Γ hY
  rw [map_mul,map_add,map_pow,map_one,ht] at he
  have hh := mul_left_cancel₀ ht' (he.trans hY.symm)
  have hq : (Γ Y - Y)^Fintype.card B = Γ Y - Y := by
    have h := map_sub (iterateFrobenius E 2 n) (Γ Y) Y
    simp only [iterateFrobenius_def] at h
    rw [hB,h]
    linear_combination hh - twice (Γ Y) + twice Y
  obtain ⟨α,hα⟩ := field_range ((algebraMap O E).comp c) hq
  exact ⟨α,sub_eq_iff_eq_add'.mp (show Γ Y - Y = (c α:E) from hα.symm)⟩

include hB in
theorem all_jumps {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {m : ℕ} (φ : O →+* CutRing R m) (c : B →+* O) (Γ : E ≃+* E)
    (γ : O ≃+* O) (σ : R ≃+* R) (hγ : ∀ y : O, Γ (y:E) = (γ y:E))
    {t : O} {α : B} {Y : E} (hY : (t:E) * (Y^(2^n) + Y) = 1) (ht : γ t = t)
    (ha : Γ Y = Y + (c α:E)) (hm : 1 ≤ m)
    (hφ : ∀ z, through m σ (φ z) = φ (γ z))
    (hσ : ∀ z, residue R (σ z) = residue R z) (b : B) :
    ∃ y, Jump γ t (c b) (c (trace n (b*α))) y := by
  have hf := fixed_constants γ c ((toResidue hm).comp φ) (residue_action φ γ σ hm hφ hσ)
  exact jump T c Γ γ hγ (by rw [← hB,FiniteField.pow_card]) hY ht (hf b) ha

end

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
