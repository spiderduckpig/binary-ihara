module

public import Ihara.Enlarge

@[expose] public section

/-!
# Coefficients of continuous cocycles

The values of a locally constant cochain on a compact group lie in a
finite-dimensional subspace of any extension field. Extend the coordinate
forms on this subspace to the whole field and solve in each coordinate.

In the other direction, one scalar linear functional detecting the
difference at one group element suffices to enlarge a binary cover.
-/

namespace UnitDistance.Ihara.Index

open Module
open _root_.Ihara
noncomputable section
set_option autoImplicit false

variable {F k Γ G : Type} [Field F] [Field k] [Group Γ] [TopologicalSpace Γ] [Group G]

section Coordinates

variable (F) [Algebra F k]

/-- A common set of scalar coordinate forms for a finite set of values.
No hypothesis on the dimension of the extension is required. -/
theorem coordinates {S : Set k} (hS : S.Finite) :
    ∃ (n : ℕ) (u : Fin n → k) (l : Fin n → k →ₗ[F] F),
      ∀ z ∈ S, ∑ i, u i * algebraMap F k (l i z) = z := by
  let V := Submodule.span F S
  let : FiniteDimensional F V := FiniteDimensional.span_of_finite F hS
  let e := finBasis F V
  obtain ⟨p,hp⟩ := V.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr V.subtype_injective)
  refine ⟨finrank F V,fun i => (e i).val,fun i => (e.coord i).comp p,?_⟩
  intro z hz
  let v : V := ⟨z,Submodule.subset_span hz⟩
  have hv : p z = v := LinearMap.congr_fun hp v
  simp only [LinearMap.comp_apply,hv,Basis.coord_apply]
  have he := congrArg V.subtype (e.sum_repr v)
  rw [map_sum] at he
  simp only [map_smul,Algebra.smul_def] at he
  refine Eq.trans ?_ he
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end Coordinates

private theorem lc_sum {X J : Type} [TopologicalSpace X] [Fintype J]
    (f : J → X → k) (hf : ∀ i, IsLocallyConstant (f i)) :
    IsLocallyConstant fun x => ∑ i, f i x := by
  classical
  have h (s : Finset J) : IsLocallyConstant fun x => ∑ i ∈ s, f i x := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact IsLocallyConstant.const 0
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i).comp₂ ih (· + ·)
  exact h Finset.univ

/-- Vanishing of continuous scalar two-cohomology ascends a field extension. -/
theorem scalarH2_baseChange (k : Type) [Field k] [Algebra F k] [CompactSpace Γ]
    (h : ScalarH2 F Γ) : ScalarH2 k Γ := by
  intro d hd hc
  obtain ⟨n,u,l,hcoord⟩ := coordinates F hd.range_finite
  have hex (i : Fin n) : ∃ b : Γ → F, IsLocallyConstant b ∧
      ∀ x y, l i (d (x,y)) = b x + b y - b (x*y) := by
    refine h (fun p => l i (d p)) (hd.comp (l i)) ?_
    intro x y z
    simpa only [map_add] using congrArg (l i) (hc x y z)
  choose b hb he using hex
  refine ⟨fun x => ∑ i, u i * algebraMap F k (b i x),
    lc_sum (fun i x => u i * algebraMap F k (b i x))
      (fun i => (hb i).comp (fun z => u i * algebraMap F k z)),?_⟩
  intro x y
  exact (hcoord (d (x,y)) (Set.mem_range_self _)).symm.trans (by
    simp only [he,map_sub,map_add,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib])

theorem scalarH2 (k : Type) [Field k] [Algebra (ZMod 2) k] [CompactSpace Γ]
    (h : ScalarH2 (ZMod 2) Γ) : ScalarH2 k Γ :=
  scalarH2_baseChange k h

section Projection

variable [Algebra F k]

/-- Taking a scalar coordinate commutes with all right differences. -/
theorem project_low (l : k →ₗ[F] F) {n : ℕ} {v : G → k} (hv : v ∈ low k G n) :
    (fun g => l (v g)) ∈ low F G n := by
  induction n generalizing v with
  | zero =>
    rw [low,level_zero,Submodule.mem_bot] at hv ⊢
    rw [hv]
    funext g
    exact map_zero l
  | succ n ih =>
    refine (mem_step _ _ _).mpr fun g => ?_
    have h := ih ((mem_step _ _ _).mp hv g)
    simp only [diff_apply,Pi.sub_apply,shift_apply,map_sub] at h
    exact h

def projectCrossed (l : k →ₗ[F] F) {ρ : Γ →* G} {n : ℕ}
    (a : crossed ρ (low k G n)) : crossed ρ (low F G n) :=
  ⟨fun x g => l (a.val x g),a.property.1.comp (fun v g => l (v g)),
    fun x => project_low l (a.property.2.1 x),by
      intro x y
      funext g
      simp only [a.property.2.2,Pi.add_apply,shift_apply,map_add]⟩

def projectCocycle (l : k →ₗ[F] F) {P : Type} [Group P] {f : P →* G} {n : ℕ}
    (a : cocycles k f n) : cocycles F f n :=
  ⟨fun x g => l (a.val x g),fun x => project_low l (a.property.1 x),by
    intro x y g
    simp only [a.property.2,map_add]⟩

end Projection

variable {I : Type} {P : I → Type} [∀ i, Group (P i)] {A : Places Γ P}
    [Algebra (ZMod 2) k]

/-- Project the global and local cocycles by the same scalar functional,
chosen to distinguish the specified fibre. -/
theorem enlarge (C : Cover A 2) {n : ℕ} (a : crossed C.ρ (low k C.G n))
    (d : ∀ i, cocycles k (C.f i) n)
    (hd : ∀ i x, (d i).val (A.e i x) = a.val (A.r i x))
    (hxy : ∃ x y, C.ρ x = C.ρ y ∧ a.val x ≠ a.val y) :
    ∃ D : Cover A 2, C.Larger D := by
  obtain ⟨x,y,he,hne⟩ := hxy
  obtain ⟨g,hg⟩ := Function.ne_iff.mp hne
  obtain ⟨l,hl⟩ := Projective.exists_dual_ne_zero (ZMod 2) (sub_ne_zero.mpr hg)
  refine C.enlarge (projectCrossed l a) (fun i => projectCocycle l (d i)) ?_
    ⟨x,y,he,?_⟩
  · intro i u
    exact congrArg (fun v : C.G → k => fun g => l (v g)) (hd i u)
  · intro h
    apply hl
    rw [map_sub,sub_eq_zero]
    exact congrFun h g

end
end UnitDistance.Ihara.Index
