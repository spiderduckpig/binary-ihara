module

public import UnitDistance.BinaryTower.TransportCyclic
public import UnitDistance.BinaryTower.TransportResult

@[expose] public section

/-! Restriction to the larger coefficient field. The kernel is
stable under every automorphism above the smaller unramified base.
The new image is exactly the specified normal subgroup. -/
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


variable (F C M : Type) [Field F] [Field C] [Field M]
    [Algebra F C] [Algebra C M] [Algebra F M] [IsScalarTower F C M]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel C] [TopologicalSpace C] [IsNonarchimedeanLocalField C]
    [Valuation.HasExtension (ValuativeRel.valuation F) (ValuativeRel.valuation C)]
    [FiniteDimensional F C] [FiniteDimensional F M] [FiniteDimensional C M]
    [IsGalois F C] [IsGalois F M] [IsGalois C M]

variable {P : Type} [Group P] (f : Gal(M/F) →* P) (H : Subgroup P) [H.Normal]

theorem exact_range (h0 : localUpperRamificationGroup F C 0 = ⊥)
    (hf : Function.Surjective f) (hi : ∀ g ∈ localUpperRamificationGroup F M 0, f g ∈ H)
    (hd : H.index = Module.finrank F C) :
    (f.comp (inc F C M)).range = H ∧
      ∀ g : Gal(M/F), f g ∈ H ↔ res F C M g = 1 := by
  let q := (QuotientGroup.mk' H).comp f
  have hp : Function.Surjective q := (QuotientGroup.mk'_surjective H).comp hf
  have hq : localUpperRamificationGroup F M 0 ≤ q.ker := by
    intro g hg
    exact (QuotientGroup.eq_one_iff _).mpr (hi g hg)
  have hr : localUpperRamificationGroup F M 0 ≤ (res F C M).ker := by
    intro g hg
    have h : res F C M g ∈ (localUpperRamificationGroup F M 0).map (res F C M) := ⟨g,hg,rfl⟩
    rw [upper_restrict,h0,Subgroup.mem_bot] at h
    exact h
  have hker := unramified_kernels F M q (res F C M) hp
    (AlgEquiv.restrictNormalHom_surjective M) hq hr (by rw [IsGalois.card_aut_eq_finrank]; exact hd)
  have he (g : Gal(M/F)) : f g ∈ H ↔ res F C M g = 1 := by
    rw [← QuotientGroup.eq_one_iff]
    change g ∈ q.ker ↔ g ∈ (res F C M).ker
    rw [hker]
  refine ⟨?_,he⟩
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    rw [MonoidHom.comp_apply,he]
    change inc F C M x ∈ (res F C M).ker
    rw [← restrict_range F C M]
    exact ⟨x,rfl⟩
  intro hy
  obtain ⟨g,rfl⟩ := hf y
  obtain ⟨x,hx⟩ := inc_lift F C M ((he g).mp hy)
  exact ⟨x,congrArg f hx⟩

theorem stable (g : Gal(M/F)) (x : Gal(M/C)) :
    f (inc F C M (action F C M g x)) = f g * f (inc F C M x) * (f g)⁻¹ := by
  rw [action_spec,map_mul,map_mul,map_inv]

theorem stable_ker (g : Gal(M/F)) (x : Gal(M/C)) :
    action F C M g x ∈ (f.comp (inc F C M)).ker ↔ x ∈ (f.comp (inc F C M)).ker := by
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.comp_apply,
    stable, mul_inv_eq_one, mul_eq_left]

theorem relative_bound (h0 : localUpperRamificationGroup F C 0 = ⊥)
    {z : ℝ} (hz : 0 ≤ z)
    (hb : ∀ t : ℝ, z < t → ∀ g ∈ localUpperRamificationGroup F M t, f g = 1)
    (t : ℝ) (ht : z < t) (g : Gal(M/C)) (hg : g ∈ localUpperRamificationGroup C M t) :
    (f.comp (inc F C M)) g = 1 := by
  apply hb t ht
  rw [← upper_unramified F C M h0 (hz.trans ht.le)]
  exact ⟨g,hg,rfl⟩

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
