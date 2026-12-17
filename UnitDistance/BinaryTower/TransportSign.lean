module

public import UnitDistance.BinaryTower.TransportAction

@[expose] public section

/-! Read the sign of the original unit directly from its common
odd-power digit. The residue identification depends only on the
two coefficient embeddings and the equivariant comparison. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section


open IsDiscreteValuationRing IsLocalRing

variable {A R W S B : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [CommRing S] [Field B] [Fintype B]
    {m e n : ℕ} {π : R} (ι : R →+* W) (j : A →+* W)
    (φ : S →+* CutRing R m) (c : B →+* S)

def Matched (v : B ≃+* ResidueField A) : Prop :=
  ∀ a x, φ (c (readDigit v a)) = red m x → residue W (ι x) = residue W (j a)

theorem match_residues [IsLocalHom ι] [IsLocalHom j] (hm : 1 ≤ m)
    (hcard : Nat.card (ResidueField A) = Fintype.card B) :
    ∃ v : B ≃+* ResidueField A, Matched ι j φ c v := by
  let : Finite (ResidueField A) := Nat.finite_of_card_ne_zero
    (by rw [hcard]; exact Fintype.card_ne_zero)
  let : Fintype (ResidueField A) := Fintype.ofFinite _
  obtain ⟨v,hv⟩ := align ((ResidueField.map ι).comp (constants φ c hm))
    (ResidueField.map j) (by rw [← Nat.card_eq_fintype_card (α:=ResidueField A),hcard])
  refine ⟨v,?_⟩
  intro a x hx
  have h := hv (readDigit v a)
  change ResidueField.map j (v (v.symm (residue A a))) =
    ResidueField.map ι (toResidue hm (φ (c (readDigit v a)))) at h
  rw [v.apply_symm_apply,hx] at h
  exact h.symm

variable (γ : S ≃+* S) (σ : R ≃+* R) (τ : W ≃+* W)

theorem residue_below [IsLocalHom ι] (he : ∀ z, τ (ι z) = ι (σ z))
    (hτ : ∀ z, residue W (τ z) = residue W z) (x : R) :
    residue R (σ x) = residue R x := by
  apply (ResidueField.map ι).injective
  change residue W (ι (σ x)) = residue W (ι x)
  rw [← he,hτ]

variable [CharP B 2]

theorem unit_character {t : S} {α : B} {v : B ≃+* ResidueField A}
    (hn : 3 ≤ n) (hB : Fintype.card B = 2^n)
    (hu : Irreducible (2:A))
    (hp : addVal R π = e) (hm : 2*e ≤ m) (ht : φ t = red m π)
    (hφ : ∀ z, through m σ (φ z) = φ (γ z))
    (hjump : ∀ b : B, ∃ y, Jump γ t (c b) (c (trace n (b*α))) y)
    (hmatch : Matched ι j φ c v)
    (he : ∀ z, τ (ι z) = ι (σ z)) (hτ : ∀ z, residue W (τ z) = residue W z)
    (hj : ∀ a, τ (j a) = j a)
    (hne : (2:W) ≠ 0) (hπ : residue W (ι π) = 0) (hfix : τ (ι π) = ι π)
    (h8 : ι π ^ 8 = 2) {a u : A} {r : W} (hu' : IsUnit u)
    (ha : u^86955 = 1+2*a) (hr : r^2 = j u) :
    τ r = r ↔ trace n (readDigit v a * α^8) = 0 := by
  have hf (x : B) : x^(2^n) = x := by rw [← hB,FiniteField.pow_card]
  have hr' : (r*(j u)^43477)^2 = 1 + 2*j a := by
    rw [odd_class hr,← map_pow,show 2*43477+1 = 86955 from rfl,ha,map_add,map_one,map_mul,map_ofNat]
  rw [← sign_odd τ (hu'.map j).ne_zero (hj u) 43477]
  exact character ι j φ c (readDigit v) γ σ τ hn hf (read_surj v)
    (fun x => (read_kernel v hu x).mp) hp hm ht hφ hjump hmatch he hτ hj hne hπ hfix h8 hr'

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
