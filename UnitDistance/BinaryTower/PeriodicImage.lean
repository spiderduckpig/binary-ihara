module

public import UnitDistance.BinaryTower.PeriodicAction
public import UnitDistance.BinaryTower.MatrixTransfer
public import UnitDistance.BinaryTower.DyadicImage
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-! Bounded local Galois quotients dominate the truncated dimensions of
any crossed ring satisfying the explicit equations. No algebraic
closure occurs in the numerical conclusion. -/
namespace UnitDistance.BinaryTower.Presentation
open Module Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

open Slope (Weights Anchors)
open Slope.Coordinates (extSpace)
open Slope.Coordinates.Cross (extend)
open Ramification.Compare (Uniform dyadic_image)

variable {R : Type} [Ring R] [Algebra k R] {C : Cut} {L r : ℕ}

structure Model (C : Cut) (L r : ℕ) (R : Type) [Ring R] [Algebra k R] where
  F : ℕ → Submodule k R
  x : ℕ → R
  u : R
  full : F 0 = ⊤
  nil : F (L+1) = ⊥
  weighted : Weights (fun n => (F n).toAddSubgroup) x
  first : u-1 ∈ F 1
  shifts : ∀ i, u * x (i+6) = x i * u
  clock : u^(2^r) = 1
  period : ∀ i, x (i+6*2^r) = x i
  anchors : Anchors C x L
  generates : ∀ A : Subring R, (∀ i, x i ∈ A) → u ∈ A → A = ⊤

namespace Model

variable (D : Model C L r R)
def filtration (n : ℕ) := (D.F n).toAddSubgroup

theorem top : D.filtration 0 = ⊤ := by rw [filtration,D.full]; rfl
theorem bot : D.filtration (L+1) = ⊥ := by rw [filtration,D.nil]; rfl

variable {N : ℕ} {p : 0 < N} (φ : Periodic.RingOf C L p →ₐ[k] R)
    (hφ : ∀ i, φ (Periodic.symbol C L p i) = D.x i)

include hφ in
theorem respects (n : ℕ) {z : Periodic.RingOf C L p} (hz : z ∈ Periodic.W C L p n) :
    φ z ∈ D.filtration n := by
  let y := Periodic.symbol C L p
  let w := gen (Periodic.rels C L p)
  have ht : φ z ∈ (level w n).map φ.toLinearMap := ⟨z,hz,rfl⟩
  rw [map_level] at ht
  apply Periodic.respect (D:=D.filtration) (φ ∘ w)
    ⟨D.weighted.unit,D.weighted.anti,D.weighted.mul,fun _ => AddSubgroup.zero_mem _⟩ _ n ht
  intro i
  change φ (gen (Periodic.rels C L p) i) ∈ D.filtration 1
  rw [← Periodic.at_fin,hφ]
  exact D.weighted.letters _

variable {J : Type} [Fintype J] [DecidableEq J] (ρ : R →+* Matrix J J k)

include hφ in
theorem ext_le (E : Type) [Field E] [CharP E 2] :
    extSpace E ((scalar ρ E).comp φ.toRingHom) (Periodic.W C L p 1) ≤
      extSpace E (scalar ρ E) (D.filtration 1) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨z,hz,rfl⟩
  exact Slope.Coordinates.base_mem _ _ (D.respects φ hφ _ hz)

theorem truncated [FiniteDimensional k R] (hρ : Function.Injective ρ) (hl : 0 < L) :
    ∃ P : Type, ∃ _gp : Group P, Finite P ∧ IsPGroup 2 P ∧
      Uniform P ((C.a:ℝ)/C.b) ∧ ∀ n, finrank k (R ⧸ D.F n) ≤
        finrank k (GroupAugmentation.A k P) - finrank k (GroupAugmentation.power k P n) := by
  have hp : 0 < 6*2^r := by positivity
  let T := Periodic.RingOf C L hp
  let : CharP T 2 := Periodic.char C hp hl
  let : Finite T := Periodic.finite C L hp
  obtain ⟨ψ,τ,hψ,hτ,hm⟩ := Periodic.action hp D.period D.anchors D.weighted D.bot D.shifts
  obtain ⟨f,hf⟩ := Periodic.dual C hl hp
  have hs (a : T) : ρ D.u * (ρ.comp ψ.toRingHom) (τ a) =
      (ρ.comp ψ.toRingHom) a * ρ D.u := by
    rw [RingHom.comp_apply,RingHom.comp_apply,← map_mul,← map_mul]
    exact congrArg ρ (hm a)
  have hc : (ρ D.u)^(2^r) = 1 := by rw [← map_pow,D.clock,map_one]
  have hb : 0 < (C.b:ℝ) := by exact_mod_cast C.den
  have hz : (C.a:ℝ) / C.b < 2 := by
    rw [div_lt_iff₀ hb]
    have := C.hi
    exact_mod_cast (by omega : C.a < 2 * C.b)
  obtain ⟨P,gP,fin,hP,hU,E,hE,h₂,π,hgen,hpi⟩ :=
    dyadic_image (ρ.comp ψ.toRingHom) C r hz (Periodic.stage_zero C L hp)
      (Periodic.trunc C L hp) (Periodic.weight C L hp) (Periodic.anchors C L hp)
      (Periodic.period C L hp) (Periodic.gr C L hp) hf τ hτ hs hc
  let := Fintype.ofFinite P
  refine ⟨P,gP,fin,hP,hU,fun n => ?_⟩
  have hg := hgen (closure (E:=E) π) (base E π)
  have hall (z : R) : scalar ρ E z ∈ closure (E:=E) π := by
    let S := (closure (E:=E) π).toSubring.comap (scalar ρ E)
    have he : S = ⊤ := by
      refine D.generates S (fun i => ?_) hg.2
      rw [← hψ i]
      exact hg.1 _
    exact (show z ∈ S by rw [he]; trivial)
  have ha (a : P) : π a-1 ∈ extSpace E (scalar ρ E) (D.filtration 1) := by
    obtain ⟨i,b,he,hy⟩ := hpi a
    have ht : extend E (ρ D.u)-1 ∈ extSpace E (scalar ρ E) (D.filtration 1) := by
      change scalar ρ E D.u-1 ∈ extSpace E (scalar ρ E) (D.filtration 1)
      rw [← map_one (scalar ρ E),← map_sub]
      exact Slope.Coordinates.base_mem _ _ D.first
    rw [he]
    exact degree_one ρ (x:=D.x) (W:=D.filtration) D.weighted ht (D.ext_le ψ hψ ρ E hy) i
  exact rank ρ π hρ (W:=D.filtration) (x:=D.x) D.weighted hall ha _ _ rfl

theorem realized [FiniteDimensional k R] (hl : 0 < L) :
    ∃ P : Type, ∃ _gp : Group P, Finite P ∧ IsPGroup 2 P ∧
      Uniform P ((C.a:ℝ)/C.b) ∧ ∀ n, finrank k (R ⧸ D.F n) ≤
        finrank k (GroupAugmentation.A k P) - finrank k (GroupAugmentation.power k P n) :=
  D.truncated (Algebra.leftMulMatrix (Module.finBasis k R)).toRingHom
    (Algebra.leftMulMatrix_injective _) hl

end Model

end
end UnitDistance.BinaryTower.Presentation
