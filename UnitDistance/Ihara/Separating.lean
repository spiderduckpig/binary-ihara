module

public import UnitDistance.Ihara.Line
public import UnitDistance.Ihara.CubicModel

@[expose] public section

/-!
# Separating coordinates through finite extensions

For t = x + Q(x)⁻² the polynomial (X-t)Q(X)²-1 has derivative Q(X)².
The Bézout identity proving separability uses only the displayed equation.
-/
namespace UnitDistance.Ihara.Line
open Seed Polynomial Curve
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000

variable {K A L : Type} [Field K] [Field A] [Field L] [Algebra k K]
  {x : K}

structure Separating (x : K) : Prop where
  transc : Transcendental k x
  finite : FiniteDimensional (Seed.rational x) K
  sep : Algebra.IsSeparable (Seed.rational x) K

theorem enlarge_base (A : Type) [Field A] [Algebra A K] {R : Type} [Field R] [Algebra R K]
    [FiniteDimensional A K] [Algebra.IsSeparable A K]
    (L : IntermediateField R K) (h : ∀ a : A, algebraMap A K a ∈ L) :
    FiniteDimensional L K ∧ Algebra.IsSeparable L K := by
  letI : Algebra A L := ((algebraMap A K).codRestrict L.toSubring h).toAlgebra
  letI : IsScalarTower A L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ⟨Module.Finite.of_restrictScalars_finite A L K,
    ⟨fun z => IsSeparable.tower_top L (Algebra.IsSeparable.isSeparable A z)⟩⟩

theorem gen_rep (z : Seed.rational x) : ∃ a b : k[X], z = aeval (gen x) a / aeval (gen x) b := by
  obtain ⟨a,b,h⟩ := (IntermediateField.mem_adjoin_simple_iff k z.val).mp z.property
  refine ⟨a,b,?_⟩
  apply (Seed.rational x).val.injective
  change (Seed.rational x).val z = (Seed.rational x).val
    (aeval (gen x) a / aeval (gen x) b)
  rw [map_div₀,← aeval_algHom_apply,← aeval_algHom_apply]
  exact h

theorem image_mem {A : Type} [Field A] [Algebra k A] (f : Seed.rational x →ₐ[k] A)
    (S : IntermediateField k A) (h : f (gen x) ∈ S) (z : Seed.rational x) : f z ∈ S := by
  obtain ⟨a,b,rfl⟩ := gen_rep z
  rw [map_div₀,← aeval_algHom_apply,← aeval_algHom_apply]
  have H (p : k[X]) : aeval (f (gen x)) p ∈ S := by
    rw [show f (gen x) = S.val ⟨_,h⟩ from rfl,aeval_algHom_apply]
    exact (aeval (⟨_,h⟩ : S) p).property
  exact div_mem (H _) (H _)

theorem subfield [CharP K 2] (u : Roots x) [Algebra k u.baseField] (h : Transcendental k x) :
    Separating (rationalIn u.baseField (gen x)) := by
  letI := u.bound.finite
  letI := u.bound.sep
  let z := rationalIn u.baseField (gen x)
  let g := overF (algebraMap (Seed.rational x) u.baseField)
  have hm : ∀ a, algebraMap (Seed.rational x) u.baseField a ∈ Seed.rational z :=
    image_mem g (Seed.rational z) (rational_x z)
  obtain ⟨hf,hs⟩ := enlarge_base (Seed.rational x) (Seed.rational z) hm
  refine ⟨?_,hf,hs⟩
  intro ha
  exact h (ha.algHom (overF u.baseField.val.toRingHom))

theorem extend_base (F : Type) [Field F] [Algebra F K] [Algebra K L] [Algebra k L]
    [FiniteDimensional F K] [Algebra.IsSeparable F K] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] (S : IntermediateField k L)
    (hm : ∀ a : F, algebraMap K L (algebraMap F K a) ∈ S) :
    FiniteDimensional S L ∧ Algebra.IsSeparable S L := by
  letI : Algebra F L := ((algebraMap K L).comp (algebraMap F K)).toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI := FiniteDimensional.trans F K L
  letI := Algebra.IsSeparable.trans F K L
  exact enlarge_base F S hm

theorem Separating.extend (h : Separating x) [Algebra k L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    Separating (algebraMap K L x) := by
  letI := h.finite
  letI := h.sep
  let g := overF ((algebraMap K L).comp (algebraMap (Seed.rational x) K))
  let z := algebraMap K L x
  have hm : ∀ a, algebraMap K L (algebraMap (Seed.rational x) K a) ∈ Seed.rational z :=
    image_mem g (Seed.rational z) (IntermediateField.mem_adjoin_simple_self _ _)
  obtain ⟨hf,hs⟩ := extend_base (K:=K) (Seed.rational x) (Seed.rational z) hm
  refine ⟨?_,hf,hs⟩
  intro ha
  exact h.transc ((isAlgebraic_algHom_iff (overF (algebraMap K L))
    (algebraMap K L).injective).mp ha)

theorem eq_sep [CharP K 2] {L : Type} [Field L] [Algebra k L] [Algebra L K] [IsScalarTower k L K]
    [CharP L 2] (h : Transcendental k x) (s : L) (hs : algebraMap L K s = coord x) :
    IsSeparable L x := by
  let f := Q.map (algebraMap k L)
  let g := (X - C s)*f^2 - 1
  have hd : derivative g = f^2 := by
    have hd : derivative (f^2) = 0 := by
      rw [pow_two,derivative_mul,mul_comm (derivative f)]
      exact Code.twice _
    simp [g,hd]
  have hg : g.Separable := by
    rw [separable_def',hd]
    exact ⟨-1,X-C s,by unfold g; ring⟩
  have hq : aeval x f = aeval x Q := (aeval_eq_aeval_map
    (IsScalarTower.algebraMap_eq k L K).symm Q x).symm
  have hz : aeval x g = 0 := by
    simp only [g,map_sub,map_mul,map_pow,aeval_X,aeval_C,map_one,hq,hs,coord]
    have hne := nonzero h Q_ne
    field_simp
    <;> linear_combination -(Code.twice (1:K))
  exact hg.of_dvd (minpoly.dvd L x hz)

variable [CharP K 2]

theorem Separating.over (h : Separating x) (F : Type) [Field F] [Algebra k F]
    [Algebra F K] [IsScalarTower k F K] (hs : IsSeparable F x) :
    FiniteDimensional F K ∧ Algebra.IsSeparable F K := by
  let T := IntermediateField.adjoin F {x}
  letI : FiniteDimensional F T := IntermediateField.adjoin.finiteDimensional hs.isIntegral
  letI : Algebra.IsSeparable F T :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable F K).mpr hs
  letI := h.finite
  letI := h.sep
  have hm : ∀ a, algebraMap (Seed.rational x) K a ∈ T :=
    image_mem (Seed.rational x).val (T.restrictScalars k)
      (show x ∈ T from IntermediateField.mem_adjoin_simple_self _ _)
  obtain ⟨hf,hsep⟩ := enlarge_base (Seed.rational x) T hm
  letI : FiniteDimensional T K := hf
  letI : Algebra.IsSeparable T K := hsep
  exact ⟨FiniteDimensional.trans F T K,Algebra.IsSeparable.trans F T K⟩

theorem transc_of_over (h : Transcendental k x) (y : K)
    (hy : IsSeparable (Seed.rational y) x) : Transcendental k y := by
  intro ha
  letI : FiniteDimensional k (Seed.rational y) := IntermediateField.adjoin.finiteDimensional ha.isIntegral
  exact h (isIntegral_trans (R:=k) x hy.isIntegral).isAlgebraic

theorem Separating.change (h : Separating x) (y : K) (hy : IsSeparable (Seed.rational y) x) :
    Separating y := by
  obtain ⟨hf,hs⟩ := h.over (Seed.rational y) hy
  exact ⟨transc_of_over h.transc y hy,hf,hs⟩

theorem Separating.coord (h : Separating x) : Separating (Line.coord x) :=
  h.change _ (eq_sep h.transc (gen (Line.coord x)) rfl)

end
end UnitDistance.Ihara.Line
