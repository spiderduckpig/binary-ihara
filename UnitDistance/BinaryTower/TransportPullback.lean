module

public import UnitDistance.BinaryTower.TransportRead
public import UnitDistance.BinaryTower.TransportSurj
public import UnitDistance.BinaryTower.TransportThrough

@[expose] public section

/-! Lift the simultaneous reading to a specified algebraic closure.
A clock-trivial element has the same unit characters as its
inertial representative. Every prescribed translation occurs in
absolute inertia with trivial action on all finite constants. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section


open UnitDistance.MixedTower.Local
open LocalFieldTheory RamificationTheory RamificationTheory.LocalField
open RamificationTheory.HilbertRamification.Higher
open RamificationTheory.DiscreteValuationField
open scoped ValuativeRel
open Finset
open ValuationTheory.DiscreteValuationField

open Slope Slope.Coordinates Slope.Coordinates.Place IsLocalRing
attribute [local instance] Slope.Coordinates.Place.inclusion

section
variable {C M Ω : Type} [Field C] [Field M] [Field Ω] [Algebra C M] [Algebra C Ω]
    [FiniteDimensional C M] [IsGalois C M] (j : M →ₐ[C] Ω)

theorem lift_sign (g : Gal(Ω/C)) {a : C} {x : M} {y : Ω}
    (hx : x^2 = algebraMap C M a) (hy : y^2 = algebraMap C Ω a) :
    g y = y ↔ pull j g x = x := by
  have hh : y^2 = j x ^ 2 := by rw [← map_pow,hx,j.commutes,hy]
  have he : g (j x) = j x ↔ pull j g x = x := by
    rw [← pull_apply]
    exact j.injective.eq_iff
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h|h
  · rw [h,he]
  rw [h,map_neg,neg_inj,he]

end

variable (k : Type) [Field k] [Fintype k]
    {E B U X : Type} [Field E] [Field B] [Field U] [Fintype B] [Fintype U]
    [Algebra (Laurent k) E] [FiniteDimensional (Laurent k) E] [IsGalois (Laurent k) E]
    (T : CompleteDVF.{0,0} E) (c : B →+* T.valuationSubring) (j : U →+* E)
    (F C Ω : Type) [Field F] [Field C] [Field Ω] [Algebra F C] [Algebra F Ω] [Algebra C Ω]
    [IsScalarTower F C Ω] [IsGalois F C]
    [ValuativeRel C] [TopologicalSpace C] [IsNonarchimedeanLocalField C]
local notation "A" => CompleteDVF.valuationSubring (localCompleteDVF C)
local notation "P" => Gal(E/Laurent k)
local notation "H₀" => H k T c
local notation "Γ" => Gal(Ω/C)

/-- The absolute map onto H and all its local constraints. -/
structure Readout (u a : X → A) (n : ℕ) (α : P → B) (z : ℝ)
    (v : B ≃+* ResidueField A) (p : Γ →* H₀) : Prop where
  onto : Function.Surjective p
  continuous : Continuous p
  bounded : Through p z
  conjugation : ∀ g : Gal(Ω/F), ∃ σ : P, ∀ x,
    p (action F C Ω g x) = MulAut.conjNormal σ (p x)
  constants : ∀ g ∈ Above C Ω 0, p g ∈ clockKernel k T c j
  translations : ∀ b, ∃ g ∈ Above C Ω 0, α (p g) = b
  signs : ∀ g, p g ∈ clockKernel k T c j →
    ∀ x (y : Ω), y^2 = algebraMap C Ω (u x:C) →
      (g y = y ↔ trace n (readDigit v (a x) * α (p g)^8) = 0)

section
variable {k T c j F C Ω}
variable {u a : X → (localCompleteDVF C).valuationSubring} {n : ℕ}
    {α : Gal(E/Laurent k) → B} {z : ℝ} {v : B ≃+* ResidueField (localCompleteDVF C).valuationSubring}
    {p : Gal(Ω/C) →* H k T c}

theorem Readout.sign_zero (h : Readout k T c j F C Ω u a n α z v p)
    (g : Γ) (hg : p g ∈ clockKernel k T c j) (hα : α (p g) = 0)
    (x : X) (y : Ω) (hy : y^2 = algebraMap C Ω (u x:C)) :
    g y = y := (h.signs g hg x y hy).mpr (by simp [hα, trace])

theorem Readout.stable (h : Readout k T c j F C Ω u a n α z v p)
    {Q : Type} [Group Q] {ρ : H₀ →* Q} (hρ : StableKernel (H₀) ρ)
    (g : Gal(Ω/F)) {x : Γ} (hx : x ∈ (ρ.comp p).ker) :
    action F C Ω g x ∈ (ρ.comp p).ker := by
  obtain ⟨σ,hσ⟩ := h.conjugation g
  rw [MonoidHom.mem_ker,MonoidHom.comp_apply,hσ]
  exact hρ σ (p x) hx

end

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero C] [IsAlgClosure C Ω] [CharP E 2] [Algebra k U]

theorem absolute_marks (i : Laurent U →ₐ[Laurent k] E)
    {D : Type} [Field D] [Algebra C D]
    {n : ℕ} (hn : 0 < n) (hB : Fintype.card B = 2^n)
    {Y : E} {α : P → B} (hY : algebraMap (Laurent k) E (s k) * (Y^(2^n)+Y) = 1)
    (hα : ∀ g : P, g Y = Y + (c (α g):E))
    (hH : (H₀).index = 2) (hu : (Fintype.card k)^2 < Fintype.card U)
    {l : ℕ} (hU : Fintype.card U = (Fintype.card B)^l)
    (hp : IsPGroup 2 P) {u a : X → A} {r : X → D} {z : ℝ}
    (hr : ∀ x, r x ^2 = algebraMap C D (u x:C))
    (h : Relative k T F C D r a n c α z) :
    ∃ (v : B ≃+* ResidueField A) (p : Γ →* H₀),
      Readout k T c (i.toRingHom.comp (const U)) F C Ω u a n α z v p := by
  obtain ⟨v,M,hM,hF,hC,ht,hfin,hgal,hfc,hgc,e,f,p,hf,hs,he,hact,hfix,hb,hb',hread⟩ := h
  let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed C
  let w : M →ₐ[C] Ω := IsAlgClosed.lift
  let b := i.toRingHom.comp (const U)
  have hi : ∀ g ∈ localUpperRamificationGroup C M 0, p g ∈ clockKernel k T c b := by
    intro g hg x
    exact (hread g hg).1 U (integral_constants T b) x
  refine ⟨v,p.comp (pull w),⟨hs.comp (pull_surjective w),
    (continuous_of_discreteTopology (f:=p)).comp (pull_continuous w),
    through_pull w p hb',?_,?_,?_,?_⟩⟩
  · intro g
    refine ⟨f (pull (w.restrictScalars F) g),?_⟩
    intro x
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,pull_action,hact]
  · intro g hg
    exact hi _ (pull_upper w hg)
  · intro y
    obtain ⟨g,hg,hgy⟩ := pole_translation k T c i hn hB hY hU y
    obtain ⟨x,rfl⟩ := hs g
    obtain ⟨a,ha,hax,_⟩ := correct_clock k T c b C M p hα hH hu hp hs hi hg
    obtain ⟨g,hg,he⟩ := lift_pull w ha
    refine ⟨g,hg,?_⟩
    rw [MonoidHom.comp_apply,he,← hax]
    apply c.injective
    apply Subtype.ext
    exact add_left_cancel ((hα (p x)).symm.trans hgy)
  intro g hg x y hy
  have ht' : e (r x)^2 = algebraMap C M (u x:C) := by rw [← map_pow,hr,e.commutes]
  obtain ⟨g',hg',heq,hval⟩ := correct_clock k T c b C M p hα hH hu hp hs hi
    (x:=pull w g) hg
  rw [lift_sign w g ht' hy,hval _ _ ht',MonoidHom.comp_apply,heq]
  exact (hread g' hg').2 x

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
