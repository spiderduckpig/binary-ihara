module

public import UnitDistance.BinaryTower.RamifiedImage
public import UnitDistance.BinaryTower.TransportRealize

@[expose] public section

/-! The exact Taylor break with no restriction on the binary
residue degree. The two cardinal arguments use the actual
residue field and its finite extension. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section


open Slope Slope.Coordinates Slope.Coordinates.Place Slope.Hasse
open UnitDistance.BinaryTower.Ramification.Local
open Finset
open scoped Classical
set_option maxHeartbeats 1800000

section
open PowerSeries Depth
variable {B E : Type} [Field B] [Field E] [Algebra (Laurent B) E]
    [CharP B 2] [CharP E 2] [FiniteDimensional (Laurent B) E]
    {A : Cut} {D : Depth E} {e : ℤ} (d : BaseDepth B D (e*A.b))
    (T : Slope.Hasse.Expansion B E) {R : Type} [Ring R] [CharP R 2] [Finite R]
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {L N : ℕ}

include d in
theorem all_depth [Fintype B] {m : ℕ} (hm : 0 < m) (hB : Fintype.card B = 2^m)
    (he : 0 ≤ e) (hN : 0 < N) (hx : ∀ i, x (i+N) = x i)
    (h₀ : W 0 = ⊤) (hn : W (L+1) = ⊥) (g : Weights W x) (h : Anchors A x L)
    (hgen : Generated (Laurent B) E (pole B x N) (s B) N) (z : E) :
    D.Bounded (e*A.a) (T.op z) := by
  have hr := mul_nonneg he (Nat.cast_nonneg (α:=ℤ) A.a)
  let S := boundedField d T hr
  have hc {n : ℕ} (hn : 0 < n) (a : E) (ha : a^(2^n) = a) : a ∈ S := by
    rw [show S = boundedField d T hr from rfl,bounded_iff,T.constants hn ha]
    exact D.bounded_C _ _
  have hh : S = ⊤ := by
    apply hgen S (hc hN)
    intro w ht
    apply adjoin_images (F:=rational B) w S
    · rintro _ ⟨⟨j,f⟩,rfl⟩
      exact coordinate_depth d T he hN hx h₀ hn g h w ht j.val f
    let v := w.comp (algebraMap (rational B) (ground B x N))
    change ∀ y, v y ∈ S
    apply adjoin_images (F:=B) v S
    · rintro _ (rfl : _ = s B)
      have hv : w (pole B x N) ∈ S := by
        rw [← inv_eq_of_mul_eq_one_right ht]
        exact S.inv_mem (S.algebraMap_mem _)
      have hp (hs : s B ∈ rational B) : v ⟨s B,hs⟩ = w (pole B x N) := by
        apply congrArg w
        exact Subtype.ext (coeffs_X B).symm
      exact (congrArg (fun y : E => y ∈ S) (hp (IntermediateField.subset_adjoin B {s B}
        (Set.mem_singleton (s B))))).mpr hv
    · intro b
      suffices v (algebraMap B (rational B) b) ^ (2^m:ℕ) = v (algebraMap B (rational B) b) from
        hc (n:=m) hm _ this
      rw [← map_pow,← map_pow,← hB,FiniteField.pow_card]
  exact (bounded_iff d T hr z).mp (show z ∈ S by rw [hh]; exact IntermediateField.mem_top)

end

section
open RamificationTheory.HilbertRamification.Higher
open RamificationTheory.HilbertRamification
open ValuationTheory.DiscreteValuationField IsDiscreteValuationRing
variable {B E : Type} [Field B] [Field E] [Algebra (Laurent B) E]
    {target : DVF.{0,0} E} [(laurentBase B).valuation.HasExtension target.valuation]
    [FiniteDimensional (Laurent B) E] [IsGalois (Laurent B) E]
    [Algebra.IsSeparable (laurentBase B).residueField target.residueField]
    (h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      (laurentBase B).toDVF target)

local instance : Fintype Gal(E/Laurent B) := Fintype.ofFinite _
local notation "O" => target.valuationSubring
local notation "A" => CompleteDVF.valuationSubring (laurentBase B)
local notation "G" => Gal(E/Laurent B)
local notation "I₀" => lowerRamificationGroup h 0
local notation "D₀" => localDepth target
local notation "a₀" => chosenRamificationGeneratorOfUniqueExtension h
local notation "g₀" => valuationSubringAutOfUniqueExtension h
local notation "i₀" => intrinsicRamificationNumberOfUniqueExtension h

open Slope.Coordinates.Place ValuedExtension
variable [Fintype B] [CharP B 2] [CharP E 2] {R : Type} [Ring R] [CharP R 2] [Finite R]
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {L N : ℕ} {Z : Cut}

theorem break_of_generated {m : ℕ} (hm : 0 < m) (hB : Fintype.card B = 2^m)
    [FiniteDimensional (laurentBase B).residueField target.residueField]
    (hN : 0 < N) (hx : ∀ i, x (i+N) = x i)
    (h₀ : W 0 = ⊤) (hl : W (L+1) = ⊥) (g : Weights W x) (hz : Anchors Z x L)
    (hgen : Generated (Laurent B) E (pole B x N) (s B) N)
    {t : ℝ} (ht : (Z.a:ℝ)/Z.b < t) : upperRamificationGroupOfUniqueExtension h t = ⊥ := by
  obtain ⟨T⟩ := expand B E
  have d := depths h
  have d' : BaseDepth B ((localDepth target).scale Z.b) ((Nat.card I₀:ℤ)*Z.b) :=
    ⟨mul_pos d.pos (by exact_mod_cast Z.den),d.time.scale _,fun f =>
      ((d.integral f).scale Z.b).weaken (by simp)⟩
  have hty := Transport.all_depth d' T hm hB d.pos.le hN hx h₀ hl g hz hgen
  let k' := (laurentBase B).residueField
  let l' := target.residueField
  letI : Fintype k' := Fintype.ofEquiv B (residueEquiv B).symm.toEquiv
  let : Finite l' := Module.finite_of_finite k'
  letI : Fintype l' := Fintype.ofFinite l'
  have hq : Fintype.card k' = 2^m := by
    rw [Fintype.card_congr (residueEquiv B).toEquiv,hB]
  have hn := Nat.mul_pos hm (Module.finrank_pos (R:=k') (M:=l'))
  have hf (a : l') : a^(2^(m*Module.finrank k' l')) = a := by
    rw [pow_mul,← hq,← Module.card_eq_pow_finrank,FiniteField.pow_card]
  exact upper_at h (Z:=Z) (ramification_numbers h T hty hn hf) ht

end

open ValuationTheory.DiscreteValuationField ValuedExtension
open RamificationTheory.HilbertRamification.Higher

variable (B : Type) [Field B] [Fintype B] [CharP B 2] {R : Type} [Ring R] [CharP R 2] [Finite R]
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {L N : ℕ} {Z : Cut}

theorem generated_limited {E : Type} [Field E] [Algebra (Laurent B) E]
    [FiniteDimensional (Laurent B) E] [IsGalois (Laurent B) E] [CharP E 2]
    {m : ℕ} (hm : 0 < m) (hB : Fintype.card B = 2^m) (hN : 0 < N) (hx : ∀ i, x (i+N) = x i)
    (h₀ : W 0 = ⊤) (hl : W (L+1) = ⊥) (g : Weights W x) (hz : Anchors Z x L)
    (hgen : Generated (Laurent B) E (pole B x N) (s B) N) :
    Limited (laurentBase B) (E:=E) Z := by
  let b := laurentBase B
  obtain ⟨target,hExt,_⟩ := exists_integralClosure_standard_fundamental_identity (L:=E) b
  let : IsScalarTower b.valuationSubring target.valuationSubring E :=
    Valuation.valuationSubring_isScalarTower_of_hasExtension b.valuation target.valuation
  let : Module.Finite b.valuationSubring target.valuationSubring :=
    moduleFinite_target_valuationSubring_of_finite_separable b target
  let : FiniteDimensional b.residueField target.residueField :=
    residueField_finiteDimensional_of_moduleFinite b target
  let : Finite b.residueField := Finite.of_injective (residueEquiv B) (residueEquiv B).injective
  have h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      b.toDVF target.toDVF := hasUniqueValuationExtension_of_finite_separable b target
  refine ⟨target,hExt,h,fun t ht => ?_⟩
  exact Transport.break_of_generated (B:=B) (target:=target.toDVF) h hm hB hN hx h₀ hl g hz hgen ht


variable (C : Type) [Field C] [Algebra B C] [Fintype C]
attribute [local instance] Slope.Coordinates.Place.inclusion

theorem bounded_field {h : ℕ} (hh : 0 < h) (r : ℕ)
    (hB : Fintype.card B = 2^h) (hC : Fintype.card C = 2^(h*2^r))
    (h₀ : W 0 = ⊤) (hl : W (L+1) = ⊥) (g : Weights W x) (hz : Anchors Z x L)
    (hx : ∀ d, x (d+h*2^r) = x d) :
    let K := Laurent B
    let N := h*2^r
    ∃ E : IntermediateField K (AlgebraicClosure K),
      ∃ _fin : FiniteDimensional K E, IsGalois K E ∧ IsPGroup 2 Gal(E/K) ∧
      Limited (laurentBase B) (E:=E) Z ∧ Nonempty (Laurent C →ₐ[K] E) ∧
      Generated K E (pole B x N) (s B) N ∧
      ∃ w : ground B x N →+* E, algebraMap K E (s B) * w (pole B x N) = 1 := by
  intro K N
  let : CharP K 2 := charP_of_injective_ringHom (algebraMap B K).injective 2
  obtain ⟨E,hf,hg,hp,hi,hs,hw⟩ := Transport.local_field B C hh r hB hC h₀ hl g hx
  let : CharP E 2 := charP_of_injective_ringHom (algebraMap K E).injective 2
  exact ⟨E,hf,hg,hp,Transport.generated_limited B hh hB (by positivity : 0 < h*2^r)
    hx h₀ hl g hz hs,hi,hs,hw⟩

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
