module

public import UnitDistance.BinaryTower.TransportRestriction
public import UnitDistance.BinaryTower.TransportConstants
public import UnitDistance.BinaryTower.TransportComparison

@[expose] public section

/-! Transfer through the smaller base and restrict back to the
larger unramified field. The precise image is the subgroup H
fixing every constant. The compatibility with conjugation also
transfers stability to every subsequent quotient. -/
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

open IsLocalRing
open UnitDistance.BinaryTower.Ramification.Local
open Slope Slope.Coordinates

section
variable {P Q : Type} [Group P] [Group Q] (U : Subgroup P) [U.Normal]

def StableKernel (ρ : U →* Q) : Prop :=
  ∀ (g : P) (x : U), ρ x = 1 → ρ (MulAut.conjNormal g x) = 1

variable (F C M : Type) [Field F] [Field C] [Field M]
    [Algebra F C] [Algebra C M] [Algebra F M] [IsScalarTower F C M]
    [IsGalois F C]

theorem stable_composite {f : Gal(M/F) →* P} {p : Gal(M/C) →* U}
    (he : ∀ g x, p (action F C M g x) = MulAut.conjNormal (f g) (p x))
    {ρ : U →* Q} (hρ : StableKernel U ρ) (g : Gal(M/F)) {x : Gal(M/C)}
    (hx : x ∈ (ρ.comp p).ker) : action F C M g x ∈ (ρ.comp p).ker := by
  rw [MonoidHom.mem_ker,MonoidHom.comp_apply,he]
  exact hρ (f g) _ hx

end

variable (k : Type) [Field k] [Fintype k] {E B X : Type} [Field E]
    [Algebra (Laurent k) E] [FiniteDimensional (Laurent k) E] [IsGalois (Laurent k) E]
    [Field B] [Fintype B] [CharP B 2]
    (T : CompleteDVF.{0,0} E) [(laurentBase k).valuation.HasExtension T.valuation]
    (h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      (laurentBase k).toDVF T.toDVF)
local notation "S" => T.valuationSubring
local notation "P" => Gal(E/Laurent k)
local notation "γ" => valuationSubringAutOfUniqueExtension h
local notation "t₀" => algebraMap (CompleteDVF.valuationSubring (laurentBase k)) S
  (seriesRing k PowerSeries.X)
variable (F C D : Type) [Field F] [Field C] [Field D] [Algebra F C] [Algebra C D]
    [Algebra F D] [IsScalarTower F C D]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel C] [TopologicalSpace C] [IsNonarchimedeanLocalField C]
    [FiniteDimensional F C] [FiniteDimensional F D] [IsGalois F C] [CharZero F]
    [Valuation.HasExtension (ValuativeRel.valuation F) (ValuativeRel.valuation C)]
local notation "A" => CompleteDVF.valuationSubring (localCompleteDVF C)

/-- The simultaneous realization, with its prescribed range over C. -/
def Relative (r : X → D) (a : X → A) (n : ℕ)
    (c : B →+* S) (α : P → B) (z : ℝ) : Prop :=
  ∃ (v : B ≃+* ResidueField A) (M : Type), ∃ _field : Field M,
    ∃ _a : Algebra F M, ∃ _b : Algebra C M, ∃ _t : IsScalarTower F C M,
    ∃ _fin : FiniteDimensional F M, ∃ _gal : IsGalois F M,
    ∃ _fc : FiniteDimensional C M, ∃ _gc : IsGalois C M,
    ∃ i : D →ₐ[C] M, ∃ f : Gal(M/F) →* P, ∃ p : Gal(M/C) →* H k T c,
      Function.Surjective f ∧ Function.Surjective p ∧
      (∀ x, (p x : P) = f (inc F C M x)) ∧
      (∀ g x, p (action F C M g x) = MulAut.conjNormal (f g) (p x)) ∧
      (∀ g, f g ∈ H k T c ↔ res F C M g = 1) ∧
      (∀ t : ℝ, z < t → ∀ g ∈ localUpperRamificationGroup F M t, f g = 1) ∧
      (∀ t : ℝ, z < t → ∀ x ∈ localUpperRamificationGroup C M t, p x = 1) ∧
      ∀ g ∈ localUpperRamificationGroup C M 0,
        (∀ (U : Type) [Field U] [Fintype U] (b : U →+* S) (y : U), (p g : P) (b y:E) = (b y:E)) ∧
        ∀ x,
        g (i (r x)) = i (r x) ↔ trace n (readDigit v (a x) * α (p g)^8) = 0

theorem restrict_marks {n d : ℕ} (hk : Fintype.card k = 2^d)
    (hb : Fintype.card B = (Fintype.card k)^2)
    (hd : Module.finrank F C = 2) (h0 : localUpperRamificationGroup F C 0 = ⊥)
    {z : ℝ} (hz : 0 ≤ z)
    {r : X → D} {a : X → A} {c : B →+* S} {α : P → B}
    (hm : MarkedUnits T F C D r a n c γ α z) :
    Relative k T F C D r a n c α z := by
  obtain ⟨v,M,hM,hF,hC,ht,hfin,hgal,i,f,hf,hbound,hread⟩ := hm
  let : CharP E 2 := charP_of_injective_ringHom ((algebraMap S E).comp c).injective 2
  let : FiniteDimensional C M := FiniteDimensional.right F C M
  let : IsGalois C M := IsGalois.tower_top_of_isGalois F C M
  have hi : ∀ g ∈ localUpperRamificationGroup F M 0, f g ∈ H k T c :=
    fun g hg b => congrArg Subtype.val ((hread g hg).1 B c b)
  obtain ⟨hrange,he⟩ := exact_range F C M f (H k T c) h0 hf hi
    ((index_H k T c hk hb).trans hd.symm)
  let p := (f.comp (inc F C M)).codRestrict (H k T c)
    (fun x => hrange ▸ (show f.comp (inc F C M) x ∈ (f.comp (inc F C M)).range from ⟨x,rfl⟩))
  have hs : Function.Surjective p := by
    intro y
    obtain ⟨x,hx⟩ : (y:P) ∈ (f.comp (inc F C M)).range := by rw [hrange]; exact y.property
    exact ⟨x,Subtype.ext hx⟩
  refine ⟨v,M,hM,hF,hC,ht,hfin,hgal,inferInstance,inferInstance,i,f,p,hf,hs,
    fun _ => rfl,?_,he,hbound,?_,?_⟩
  · intro g x
    exact Subtype.ext (stable F C M f g x)
  · intro t ht x hx
    exact Subtype.ext (relative_bound F C M f h0 hz hbound t ht x hx)
  intro g hg
  have hg' : inc F C M g ∈ localUpperRamificationGroup F M 0 := by
    rw [← upper_unramified F C M h0 le_rfl]
    exact ⟨g,hg,rfl⟩
  exact ⟨fun U _ _ b y => congrArg Subtype.val ((hread _ hg').1 U b y),(hread _ hg').2⟩

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
