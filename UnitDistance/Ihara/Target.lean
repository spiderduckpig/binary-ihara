module

public import UnitDistance.Ihara.Parameters
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Tower
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.EReal.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-!
# A function-field statement of the binary Ihara problem

Normalize the two standard affine charts of the projective line in a
one-variable function field. Rational points are evaluations on the first
chart and evaluations over infinity on the second. The genus is the dimension
of the two-chart Čech quotient for the structure sheaf. It is required to be
finite explicitly. All rings in the definition are specified by integrality.
-/

namespace UnitDistance.Ihara
open Filter Module
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Curve
abbrev F := ZMod 2
variable {K : Type} [Field K] [Algebra F K]

def normalization (s : Set K) : Subalgebra F K :=
  (integralClosure (Algebra.adjoin F s) K).restrictScalars F

def coordinate (x : K) : normalization {x} :=
  ⟨x, (integralClosure (Algebra.adjoin F ({x} : Set K)) K).algebraMap_mem
    ⟨x, Algebra.subset_adjoin (Set.mem_singleton x)⟩⟩

/-- The second summand counts precisely the fiber of the reciprocal coordinate
over zero, so no point of the overlap is counted twice. -/
def Points (x : K) : Type :=
  (normalization {x} →ₐ[F] F) ⊕
    {e : normalization {x⁻¹} →ₐ[F] F // e (coordinate x⁻¹) = 0}

def boundaries (x : K) : Submodule F K :=
  (normalization {x}).toSubmodule ⊔ (normalization {x⁻¹}).toSubmodule

def H1 (x : K) : Submodule F (K ⧸ boundaries x) :=
  (normalization {x,x⁻¹}).toSubmodule.map (boundaries x).mkQ

/-- The full constant field, one separating coordinate and the two normalized
charts. A lower bound on the number of points suffices. -/
def Witness (x : K) (g n : ℕ) : Prop :=
  Transcendental F x ∧
  FiniteDimensional (IntermediateField.adjoin F ({x} : Set K)) K ∧
  Algebra.IsSeparable (IntermediateField.adjoin F ({x} : Set K)) K ∧
  (∀ y : K, IsAlgebraic F y → ∃ c : F, algebraMap F K c = y) ∧
  FiniteDimensional F (H1 x) ∧ finrank F (H1 x) = g ∧
  Nonempty (Fin n ↪ Points x)

def HasCurve (g n : ℕ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (x : L), Witness x g n

/-- Take the supremum in the extended reals, with zero included. -/
def score (g : ℕ) : EReal :=
  sSup (insert 0 {r | ∃ n : ℕ, HasCurve g n ∧ r = ((n:ℝ) / (g:ℝ) : ℝ)})

def ihara : EReal := limsup score atTop

theorem score_ge {g n : ℕ} (h : HasCurve g n) :
    (((n:ℝ) / (g:ℝ) : ℝ) : EReal) ≤ score g :=
  le_sSup (Set.mem_insert_of_mem _ ⟨n,h,rfl⟩)

/-- The degree, genus and split-place information needed from finite covers.
No genus-zero convention enters the limit. -/
def Layers : Prop :=
  ∀ m : ℕ, ∃ d g : ℕ, m ≤ d ∧ d ≤ g ∧ (g:ℝ) ≤ 1 + (d:ℝ) * (genusSlope:ℝ) ∧
    HasCurve g (96*d)

theorem from_layers (h : Layers) : ((target : ℝ) : EReal) ≤ ihara := by
  have hs : 0 < (genusSlope:ℝ) := by
    exact_mod_cast (show 0 < genusSlope from (by norm_num : (0:ℚ) < 148).trans slope_gt)
  have he : (target:ℝ) = 96 / (genusSlope:ℝ) := by exact_mod_cast ratio_eq.symm
  unfold ihara
  apply (le_limsup_iff (f:=atTop) (u:=score)).mpr
  intro y hy
  obtain ⟨r,hyr,hr⟩ := EReal.exists_between_coe_real hy
  have hr' := EReal.coe_lt_coe_iff.mp hr
  rw [he,lt_div_iff₀ hs] at hr'
  have hgap : 0 < 96 - r * (genusSlope:ℝ) := sub_pos.mpr hr'
  obtain ⟨N,hN⟩ := exists_nat_gt (r / (96 - r * (genusSlope:ℝ)))
  rw [div_lt_iff₀ hgap] at hN
  rw [frequently_atTop]
  intro m
  obtain ⟨d,g,hd,hg,hb,hc⟩ := h (max (max N m) 1)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hg' : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  refine ⟨g,by omega,hyr.trans_le ((EReal.coe_le_coe_iff.mpr ?_).trans (score_ge hc))⟩
  rw [le_div_iff₀ hg']
  push_cast
  by_cases hr0 : 0 ≤ r
  · have hn : (N:ℝ) ≤ d := by exact_mod_cast (show N ≤ d by omega)
    have hv := hN.trans_le (mul_le_mul_of_nonneg_right hn hgap.le)
    nlinarith only [hv, mul_le_mul_of_nonneg_left hb hr0]
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hr0) hg'.le).trans (by positivity)

end Curve
end
end UnitDistance.Ihara
