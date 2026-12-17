module

public import UnitDistance.Ihara.ChartGenus
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

/-!
# From finitely many local principal parts to the two affine charts

Multiplication by 1/t is surjective and locally nilpotent on principal
parts. Thus every stable subspace of finite codimension equals the whole
space. Applied to the functions on the overlap this gives the approximation
needed to identify the Čech quotient, with no general approximation theorem.
-/
namespace UnitDistance.Ihara
open Module LinearMap Submodule
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace Index
variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]

theorem stable_eq_top (M : Submodule k W) [FiniteDimensional k (W ⧸ M)]
    (S : W →ₗ[k] W) (hs : Function.Surjective S)
    (hn : ∀ y, ∃ n : ℕ, (S ^ n) y = 0) (hm : ∀ y ∈ M, S y ∈ M) : M = ⊤ := by
  let G : (W ⧸ M) →ₗ[k] (W ⧸ M) := M.mapQ M S (fun y hy => hm y hy)
  have hsur : Function.Surjective G := by
    intro y
    obtain ⟨a,rfl⟩ := M.mkQ_surjective y
    obtain ⟨z,rfl⟩ := hs a
    exact ⟨M.mkQ z,rfl⟩
  have hG : Function.Injective G := LinearMap.injective_iff_surjective.mpr hsur
  have hpre (x : W) (hx : S x ∈ M) : x ∈ M := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    apply hG
    rw [map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hx
  rw [eq_top_iff']
  intro y
  obtain ⟨n,h⟩ := hn y
  have hmem : (S^n) y ∈ M := h.symm ▸ M.zero_mem
  clear h
  induction n with
  | zero => exact hmem
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply] at hmem
    exact ih (hpre _ hmem)

theorem parts_equiv (A B U : Submodule k V) (D : V →ₗ[k] W)
    (hau : A ≤ U) (hbu : B ≤ U)
    (hs : Function.Surjective (D.domRestrict U))
    (hk : ∀ z ∈ U, D z = 0 ↔ z ∈ B) :
    Nonempty ((U.map (A ⊔ B).mkQ) ≃ₗ[k] (W ⧸ A.map D)) := by
  let f := (A ⊔ B).mkQ.domRestrict U
  let g := (A.map D).mkQ.comp (D.domRestrict U)
  have hs' : Function.Surjective g := (A.map D).mkQ_surjective.comp hs
  have he : ker f = ker g := by
    ext u
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    change (A ⊔ B).mkQ (u:V) = 0 ↔ (A.map D).mkQ (D (u:V)) = 0
    rw [show ∀ (N : Submodule k V) (x : V), N.mkQ x = 0 ↔ x ∈ N from
        fun _ _ => Submodule.Quotient.mk_eq_zero _,
      show ∀ (N : Submodule k W) (x : W), N.mkQ x = 0 ↔ x ∈ N from
        fun _ _ => Submodule.Quotient.mk_eq_zero _]
    constructor
    · intro h
      obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp h
      refine ⟨a,ha,?_⟩
      rw [← he,map_add,(hk b (hbu hb)).mpr hb,add_zero]
    · rintro ⟨a,ha,h⟩
      refine Submodule.mem_sup.mpr ⟨a,ha,(u:V)-a,?_,by abel⟩
      exact (hk _ (U.sub_mem u.property (hau ha))).mp (by rw [map_sub,h,sub_self])
  rw [← LinearMap.range_domRestrict]
  exact ⟨f.quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq _ _ he).trans (g.quotKerEquivOfSurjective hs'))⟩

end Index

namespace Curve
variable {K W : Type} [Field K] [Algebra F K] [AddCommGroup W] [Module F W]

theorem normalization_mono {s t : Set K} (hst : s ⊆ t) : normalization s ≤ normalization t := by
  let A := Algebra.adjoin F s
  let B := Algebra.adjoin F t
  have h : A ≤ B := Algebra.adjoin_mono hst
  letI : Algebra A B := (Subalgebra.inclusion h).toRingHom.toAlgebra
  letI : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro z hz
  change z ∈ integralClosure A K at hz
  change z ∈ integralClosure B K
  exact (mem_integralClosure_iff _ _).mpr ((mem_integralClosure_iff _ _).mp hz).tower_top

theorem affine_le (x : K) : affine x ≤ overlap x :=
  normalization_mono (by intro y hy; simp_all)

theorem other_le (x : K) : other x ≤ overlap x :=
  normalization_mono (by intro y hy; simp_all)

/-- Records an actual map taking elements of a finite function field to the
tuple of their principal parts above infinity. -/
structure Parts (x : K) (W : Type) [AddCommGroup W] [Module F W] where
  read : K →ₗ[F] W
  lower : W →ₗ[F] W
  shift : ∀ z, lower (read z) = read (x⁻¹*z)
  onto : Function.Surjective lower
  nilpotent : ∀ v, ∃ n : ℕ, (lower^n) v = 0
  kernel : ∀ z ∈ overlap x, read z = 0 ↔ z ∈ other x
  finite : FiniteDimensional F (W ⧸ (affine x).map read)

namespace Parts
variable {x : K} (P : Parts x W)

theorem approximation : Function.Surjective (P.read.domRestrict (overlap x)) := by
  let M := (overlap x).map P.read
  letI := P.finite
  have h : (affine x).map P.read ≤ M := Submodule.map_mono (affine_le x)
  letI : FiniteDimensional F (W ⧸ M) :=
    FiniteDimensional.of_surjective (Submodule.factor h) (Submodule.factor_surjective h)
  rw [← LinearMap.range_eq_top,LinearMap.range_domRestrict]
  apply Index.stable_eq_top M P.lower P.onto P.nilpotent
  rintro _ ⟨y,hy,rfl⟩
  have hx : x⁻¹ ∈ overlap x := other_le x (coordinate x⁻¹).property
  exact ⟨x⁻¹*y,(normalization {x,x⁻¹}).mul_mem hx hy,(P.shift y).symm⟩

theorem genus :
    FiniteDimensional F (H1 x) ∧ finrank F (H1 x) = finrank F (W ⧸ (affine x).map P.read) := by
  letI := P.finite
  obtain ⟨e⟩ := Index.parts_equiv (affine x) (other x) (overlap x) P.read
    (affine_le x) (other_le x) P.approximation P.kernel
  exact ⟨FiniteDimensional.of_injective e.toLinearMap e.injective,e.finrank_eq⟩

end Parts
end Curve
end
end UnitDistance.Ihara
