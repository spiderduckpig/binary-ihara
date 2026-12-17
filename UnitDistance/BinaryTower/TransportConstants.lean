module

public import UnitDistance.BinaryTower.TransportDyadic
public import UnitDistance.BinaryTower.TransportSign
public import UnitDistance.BinaryTower.TransportTower

@[expose] public section

/-! The canonical subgroup fixing the larger field of constants.
The order-two assertion uses the quadratic trace and norm, and
the smaller Laurent residue cardinal rules out a trivial action. -/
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

open UnitDistance.BinaryTower.Ramification.Local
open Slope Slope.Coordinates IsLocalRing

variable (k : Type) [Field k] [Fintype k] {E B : Type} [Field E]
    [Algebra (Laurent k) E] [Field B] [Fintype B]
    (T : CompleteDVF.{0,0} E) (c : B →+* T.valuationSubring)
local notation "S" => T.valuationSubring
local notation "P" => Gal(E/Laurent k)
local notation "j" => RingHom.comp (algebraMap S E) c

def H : Subgroup P where
  carrier := {g | ∀ b : B, g (c b:E) = (c b:E)}
  one_mem' _ := rfl
  mul_mem' hg hf b := by rw [AlgEquiv.mul_apply,hf b,hg b]
  inv_mem' {g} hg b := g.injective (by rw [hg b]; exact g.apply_symm_apply _)

theorem mem_H (g : P) : g ∈ H k T c ↔ ∀ b : B, g (c b:E) = (c b:E) := Iff.rfl

instance normal_H : (H k T c).Normal where
  conj_mem g hg x := by
    intro b
    have hp : (x⁻¹ : P) (c b:E) ^ Fintype.card B = (x⁻¹ : P) (c b:E) := by
      change (x⁻¹ : P) (j b) ^ Fintype.card B = (x⁻¹ : P) (j b)
      rw [← map_pow,← map_pow,FiniteField.pow_card]
    obtain ⟨a,ha⟩ := field_range j hp
    rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,← ha]
    change x (g (c a:E)) = _
    rw [(mem_H k T c g).mp hg a]
    change x (j a) = _
    rw [ha]
    exact x.apply_symm_apply _

theorem smaller (g : P) {x : E} (hx : x^(Fintype.card k) = x) : g x = x := by
  let e : k →+* Laurent k := (algebraMap (PowerSeries k) (Laurent k)).comp PowerSeries.C
  obtain ⟨a,rfl⟩ := field_range ((algebraMap (Laurent k) E).comp e) hx
  exact g.commutes _

section
variable [CharP E 2] {d : ℕ}

theorem add_q (hk : Fintype.card k = 2^d) (x y : E) : (x+y)^(Fintype.card k) = x^(Fintype.card k)+y^(Fintype.card k) := by
  rw [hk]
  simpa only [iterateFrobenius_def] using map_add (iterateFrobenius E 2 d) x y

theorem conjugates (hk : Fintype.card k = 2^d) (g : P) {x : E} (hx : x^((Fintype.card k)^2) = x) : g x = x ∨ g x = x^(Fintype.card k) := by
  have hs : g (x+x^(Fintype.card k)) = x+x^(Fintype.card k) := by
    apply smaller k
    rw [add_q k hk,← pow_mul,← sq,hx,add_comm]
  have hp : g (x*x^(Fintype.card k)) = x*x^(Fintype.card k) := by
    apply smaller k
    rw [mul_pow,← pow_mul,← sq,hx,mul_comm]
  rw [map_add] at hs
  rw [map_mul] at hp
  have he : (g x-x)*(g x-x^(Fintype.card k)) = 0 := by
    linear_combination g x * hs - hp
  rwa [mul_eq_zero,sub_eq_zero,sub_eq_zero] at he

theorem moved_H (hk : Fintype.card k = 2^d) (hB : Fintype.card B = (Fintype.card k)^2) {g : P} (hg : g ∉ H k T c) (b : B) :
    g (j b) = j b ^ (Fintype.card k) := by
  have he (x : B) : g (j x) = j x ∨ g (j x) = j x ^ (Fintype.card k) :=
    conjugates k hk g (by rw [← hB,← map_pow,FiniteField.pow_card])
  rw [mem_H] at hg
  push Not at hg
  obtain ⟨a,ha⟩ := hg
  have h₁ := (he a).resolve_left ha
  rcases he b with hb | hb
  · rcases he (a+b) with hh|hh
    · rw [map_add,map_add,hb] at hh
      exact (ha (add_right_cancel hh)).elim
    rw [map_add,map_add,h₁,add_q k hk] at hh
    exact add_left_cancel hh
  · exact hb

end

variable [(laurentBase k).valuation.HasExtension T.valuation]
    [FiniteDimensional (Laurent k) E] [IsGalois (Laurent k) E]

theorem proper_H (hB : Fintype.card B = (Fintype.card k)^2) : ∃ g, g ∉ H k T c := by
  by_contra! h
  let A := (laurentBase k).valuationSubring
  have hh (b : B) : ∃ a : A, algebraMap A S a = c b := by
    have hf : (c b:E) ∈ IntermediateField.fixedField (⊤ : Subgroup P) :=
      (IntermediateField.mem_fixedField_iff _ _).mpr fun g _ => (mem_H k T c g).mp (h g) b
    rw [IsGalois.fixedField_top] at hf
    obtain ⟨a,ha⟩ := IntermediateField.mem_bot.mp hf
    have hv : (laurentBase k).valuation a ≤ 1 := by
      rw [← Valuation.HasExtension.val_map_le_one_iff
        (vR:=(laurentBase k).valuation) (vA:=T.valuation),ha]
      exact (c b).property
    exact ⟨⟨a,hv⟩,Subtype.ext ha⟩
  choose y hy using hh
  let : IsLocalHom (algebraMap A S) := integer_local (laurentBase k) T
  have hi : Function.Injective (fun b => residue A (y b)) := by
    intro a b he
    apply ((residue S).comp c).injective
    rw [RingHom.comp_apply,RingHom.comp_apply,← hy,← hy]
    exact congrArg (ResidueField.map (algebraMap A S)) he
  have hle := Fintype.card_le_of_injective (fun b => residueEquiv k (residue A (y b)))
    ((residueEquiv k).injective.comp hi)
  rw [hB] at hle
  exact (pow_lt_pow_right₀ (Fintype.one_lt_card : 1 < (Fintype.card k))
    (show 1 < 2 by decide)).not_ge (by rwa [pow_one])

theorem index_H [CharP E 2] {d : ℕ} (hk : (Fintype.card k) = 2^d) (hB : Fintype.card B = (Fintype.card k)^2) :
    (H k T c).index = 2 := by
  obtain ⟨g,hg⟩ := proper_H k T c hB
  refine Subgroup.index_eq_two_iff_exists_notMem_and.mpr ⟨g,hg,?_⟩
  intro x
  by_cases hx : x ∈ H k T c
  · exact Or.inr hx
  left
  intro b
  change x (g (j b)) = j b
  rw [moved_H k T c hk hB hg,map_pow,moved_H k T c hk hB hx,← pow_mul,← sq,← hB,
    ← map_pow,FiniteField.pow_card]

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
