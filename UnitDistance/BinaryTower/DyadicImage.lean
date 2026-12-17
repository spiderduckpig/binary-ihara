module

public import UnitDistance.BinaryTower.DyadicTransfer

@[expose] public section

/-! The bounded quotient and generating representation on every
characteristic-zero local field with 64 residue elements. The same
finite group works at all four dyadic places. -/
namespace UnitDistance.BinaryTower.Ramification.Compare
open ValuationTheory IsDiscreteValuationRing IsLocalRing Finset
set_option autoImplicit false
set_option maxHeartbeats 1960000
noncomputable section

open LocalFieldTheory Slope Slope.Coordinates Slope.Coordinates.Place Slope.Coordinates.Cross
open scoped ValuativeRel

def Uniform (P : Type) [Group P] (z : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K], Nat.card (localCompleteDVF K).residueField = 64 →
      Realized K P z

theorem uniform_of_depth {P : Type} [Group P] {z : ℝ} (h : AtDepth P z 1) :
    Uniform P z := by
  intro K _ _ _ _ _ hc
  refine h K ⟨hc,?_⟩
  let A := (localCompleteDVF K).valuationSubring
  let : Finite (ResidueField A) := Nat.finite_of_card_ne_zero (hc.trans_ne (by decide))
  let : Fintype (ResidueField A) := Fintype.ofFinite _
  let B := GaloisField 2 6
  let : Fintype B := Fintype.ofFinite _
  let e : ResidueField A ≃+* B := FiniteField.ringEquivOfCardEq (by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
    exact hc.trans (GaloisField.card 2 6 (by decide)).symm)
  rw [pow_one,← IsLocalRing.residue_eq_zero_iff]
  apply e.injective
  rw [map_zero,map_ofNat,map_ofNat]
  exact CharP.cast_eq_zero B 2

variable {R : Type} [Ring R] [CharP R 2] [Finite R] {W : ℕ → AddSubgroup R}
    {x : ℕ → R} {L : ℕ} {f : ℕ → R →+ k}
    {J : Type} [Fintype J] [DecidableEq J] (ρ : R →+* Matrix J J k) {u : Matrix J J k}

theorem dyadic_image (Z : Cut) (r : ℕ) (hz : (Z.a:ℝ)/Z.b < 2)
    (h₀ : W 0 = ⊤) (hl : W (L+1) = ⊥) (g : Weights W x)
    (hZ : Anchors Z x L) (hx : ∀ d, x (d+6*2^r) = x d) (hg : Graded W x (6*2^r))
    (hd : Dual W x (6*2^r) f) (τ : R →+* R) (hτ : ∀ d, x (d+6) = τ (x d))
    (hm : ∀ a, u * ρ (τ a) = ρ a * u) (hc : u^(2^r) = 1) :
    ∃ P : Type, ∃ _gp : Group P, Finite P ∧ IsPGroup 2 P ∧ Uniform P ((Z.a:ℝ)/Z.b) ∧
      ∃ E : Type, ∃ _field : Field E, ∃ _hc : CharP E 2,
        ∃ π : P →* Matrix J J E, (∀ S : Subalgebra E (Matrix J J E),
          (∀ σ, π σ ∈ S) → (∀ z, extend E (ρ z) ∈ S) ∧ extend E u ∈ S) ∧
          ∀ σ, ∃ n : ℕ, ∃ a : Matrix J J E, π σ = a * (extend E u)^n ∧
            a - 1 ∈ extSpace E ((extend E).comp ρ) (W 1) := by
  let B := GaloisField 2 6
  let C := GaloisField 2 (6*2^r)
  let : Fintype B := Fintype.ofFinite _
  let : Fintype C := Fintype.ofFinite _
  have hB : Fintype.card B = 64 :=
    (Nat.card_eq_fintype_card (α:=B)).symm.trans (GaloisField.card 2 6 (by decide))
  have hC : Fintype.card C = 2^(6*2^r) :=
    (Nat.card_eq_fintype_card (α:=C)).symm.trans (GaloisField.card 2 _ (by positivity))
  have hdiv : Module.finrank (ZMod 2) B ∣ Module.finrank (ZMod 2) C := by
    unfold B C
    rw [GaloisField.finrank 2 (by decide),GaloisField.finrank 2 (by positivity)]
    exact dvd_mul_right _ _
  obtain ⟨i⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdiv
  let : Algebra B C := i.toRingHom.toAlgebra
  obtain ⟨E,he,ha,hp,hb,_,hu,hw⟩ := Local.bounded_image B C ρ Z r hB hC h₀ hl g hZ hx
    hg hd τ hτ hm hc
  exact ⟨Gal(E/Laurent B),inferInstance,inferInstance,hp,
    uniform_of_depth (of_limited B hB Z hz hb),E,inferInstance,hu,hw⟩

end
end UnitDistance.BinaryTower.Ramification.Compare
