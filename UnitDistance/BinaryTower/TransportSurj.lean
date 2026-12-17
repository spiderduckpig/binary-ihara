module

public import UnitDistance.BinaryTower.TransportAbsolute

@[expose] public section

/-! Every finite upper-group element lifts to the absolute upper
group, by compactness over finite Galois intermediate fields. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section


open UnitDistance.MixedTower.Local
open LocalFieldTheory RamificationTheory RamificationTheory.LocalField
open RamificationTheory.HilbertRamification.Higher
open RamificationTheory.DiscreteValuationField
open scoped ValuativeRel
open Finset
open ValuationTheory.DiscreteValuationField

open IntermediateField

variable (C Ω : Type) [Field C] [Field Ω] [Algebra C Ω]
    [ValuativeRel C] [TopologicalSpace C] [IsNonarchimedeanLocalField C]
local notation "Γ" => Gal(Ω/C)

theorem upper_sub {A E : IntermediateField C Ω} [FiniteDimensional C A] [IsGalois C A]
    [FiniteDimensional C E] [IsGalois C E] (hle : A ≤ E) {g : Γ} {t : ℝ}
    (hg : AlgEquiv.restrictNormalHom E g ∈ localUpperRamificationGroup C E t) :
    AlgEquiv.restrictNormalHom A g ∈ localUpperRamificationGroup C A t := by
  let : Algebra A E := (IntermediateField.inclusion hle).toAlgebra
  let : IsScalarTower C A E := IsScalarTower.of_algebraMap_eq (congrFun rfl)
  let : IsScalarTower A E Ω := IsScalarTower.of_algebraMap_eq (congrFun rfl)
  rw [← upper_restrict C A E, IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply A E]
  exact ⟨_,hg,rfl⟩

variable [IsAlgClosure C Ω] [CharZero C]

theorem some_lift {A E : IntermediateField C Ω} [FiniteDimensional C A] [IsGalois C A]
    [FiniteDimensional C E] [IsGalois C E] (hle : A ≤ E) {t : ℝ}
    {g : Gal(A/C)} (hg : g ∈ localUpperRamificationGroup C A t) :
    ∃ σ : Γ, AlgEquiv.restrictNormalHom A σ = g ∧
      AlgEquiv.restrictNormalHom E σ ∈ localUpperRamificationGroup C E t := by
  let : Algebra A E := (IntermediateField.inclusion hle).toAlgebra
  let : IsScalarTower C A E := IsScalarTower.of_algebraMap_eq (congrFun rfl)
  let : IsScalarTower A E Ω := IsScalarTower.of_algebraMap_eq (congrFun rfl)
  rw [← upper_restrict C A E] at hg
  obtain ⟨a,ha,rfl⟩ := hg
  obtain ⟨σ,hσ⟩ := AlgEquiv.restrictNormalHom_surjective Ω a
  exact ⟨σ,by rw [IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply A E,hσ],hσ.symm ▸ ha⟩

theorem lift_upper {A : IntermediateField C Ω} [FiniteDimensional C A] [IsGalois C A]
    {g : Gal(A/C)} {t : ℝ} (hg : g ∈ localUpperRamificationGroup C A t) :
    ∃ σ ∈ Above C Ω t, AlgEquiv.restrictNormalHom A σ = g := by
  let D (E : FiniteGaloisIntermediateField C Ω) : Set Γ :=
    {σ | AlgEquiv.restrictNormalHom A σ = g ∧
      AlgEquiv.restrictNormalHom E σ ∈ localUpperRamificationGroup C E t}
  have hd : Directed (· ⊇ ·) D := by
    intro E F
    refine ⟨E ⊔ F,?_,?_⟩
    · intro σ hs
      exact ⟨hs.1,upper_sub C Ω (A:=E.toIntermediateField)
        (E:=(E ⊔ F).toIntermediateField) le_sup_left hs.2⟩
    · intro σ hs
      exact ⟨hs.1,upper_sub C Ω (A:=F.toIntermediateField)
        (E:=(E ⊔ F).toIntermediateField) le_sup_right hs.2⟩
  have hn (E : FiniteGaloisIntermediateField C Ω) : (D E).Nonempty := by
    let B := FiniteGaloisIntermediateField.mk A
    let F := (B ⊔ E).toIntermediateField
    obtain ⟨σ,hs,he⟩ := some_lift C Ω (E:=F) le_sup_left hg
    exact ⟨σ,hs,upper_sub C Ω (A:=E.toIntermediateField) (E:=F) le_sup_right he⟩
  have hc (E : FiniteGaloisIntermediateField C Ω) : IsClosed (D E) := by
    let S : Set Gal(E/C) := localUpperRamificationGroup C E t
    exact (isClosed_eq (InfiniteGalois.restrictNormalHom_continuous A) continuous_const).inter
      ((Set.toFinite S).isClosed.preimage (InfiniteGalois.restrictNormalHom_continuous E.toIntermediateField))
  obtain ⟨σ,hσ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed D
    hd hn (fun E => (hc E).isCompact) hc
  have hh := Set.mem_iInter.mp hσ
  exact ⟨σ,fun E _ _ => (hh (FiniteGaloisIntermediateField.mk E)).2,
    (hh (FiniteGaloisIntermediateField.mk A)).1⟩

variable {C Ω} {M : Type} [Field M] [Algebra C M] [FiniteDimensional C M] [IsGalois C M]
    (i : M →ₐ[C] Ω)

theorem lift_pull {g : Gal(M/C)} {t : ℝ} (hg : g ∈ localUpperRamificationGroup C M t) :
    ∃ σ ∈ Above C Ω t, pull i σ = g := by
  let e := i.equivFieldRange
  let : FiniteDimensional C i.fieldRange := e.toLinearEquiv.finiteDimensional
  let : IsGalois C i.fieldRange := IsGalois.of_algEquiv e
  have h : AlgEquiv.autCongr e g ∈ localUpperRamificationGroup C i.fieldRange t := by
    rw [← localUpperRamificationGroup_map_autCongr C M _ e]
    exact ⟨g,hg,rfl⟩
  obtain ⟨σ,hσ,he⟩ := lift_upper C Ω h
  refine ⟨σ,hσ,?_⟩
  change (AlgEquiv.autCongr e).symm (AlgEquiv.restrictNormalHom i.fieldRange σ) = _
  rw [he,MulEquiv.symm_apply_apply]

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
