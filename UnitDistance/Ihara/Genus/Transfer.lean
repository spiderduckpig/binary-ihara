module

public import UnitDistance.Ihara.Genus.Witness
public import UnitDistance.Ihara.Genus.Relative

@[expose] public section

/-!
# Principal parts of the cover in either affine frame

At each pole, the equivariant tuples in the chosen coordinates
decompose into the product of the branch fields. Quotienting in
each branch by its valuation ring realizes the principal parts of
the normalized curve. This construction commutes with localization
of the global affine order.
-/
namespace UnitDistance.Ihara.Genus
open _root_.Ihara _root_.Ihara.Index
open Curve Six Sites Triangular LaurentSeries LinearMap
open scoped Classical Series
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 3300
set_option maxRecDepth 3000

section
variable {K I : Type} [Field K] {B V : I → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    (P : (Σ i, B i) → Place K) (e : ∀ i, V i ≃+ (∀ b, (P ⟨i,b⟩).L))

def components : (∀ i, V i) →ₗ[F] Place.Space P :=
  AddMonoidHom.toZModLinearMap 2 {
    toFun x j := (P j).part (e j.1 (x j.1) j.2)
    map_zero' := by
      funext j
      change (P j).part (e j.1 0 j.2) = 0
      rw [map_zero,Pi.zero_apply,map_zero]
    map_add' := by
      intro x y
      funext j
      change (P j).part (e j.1 (x j.1 + y j.1) j.2) = _
      rw [map_add,Pi.add_apply,map_add]
      rfl }

theorem components_onto : Function.Surjective (components P e) := by
  intro y
  choose u hu using fun j => (P j).B.mkQ_surjective (y j)
  choose x hx using fun i => (e i).surjective fun b => u ⟨i,b⟩
  refine ⟨x,funext fun j => ?_⟩
  exact (congrArg (P j).part (congrFun (hx j.1) j.2)).trans (hu j)

theorem components_zero [Algebra F K] (x : ∀ i, V i) : components P e x = 0 ↔
    ∀ i b, (P ⟨i,b⟩).ν (e i (x i) b) ≤ 1 := by
  exact ⟨fun h i b => ((P ⟨i,b⟩).part_zero _).mp (congrFun h ⟨i,b⟩),
    fun h => funext fun j => ((P j).part_zero _).mpr (h j.1 j.2)⟩
end

variable {S : Type} {f : S → ℕ} {n g₀ : ℕ} (s : SeedData S f n g₀)
    (M : ∀ i, Model (s.R i)) (C : Cover (places s M) 2)
    {J : Type} (A : Coordinates C ⊥ J)

def branchEquiv (i : s.I) :
    (J → (s.R i)⸨X⸩) ≃+ (∀ b, (poles s M C ⟨i,b⟩).L) :=
  (A.localBasis i).toAddEquiv.trans (C.modelProduct ⊥ i (concrete s M i)).toAddEquiv

def coverParts : Vectors s J →ₗ[F] Place.Space (poles s M C) :=
  components (poles s M C) (branchEquiv s M C A)

theorem coverParts_onto : Function.Surjective (coverParts s M C A) :=
  components_onto (poles s M C) (branchEquiv s M C A)

theorem ker_coverParts :
    ker (coverParts s M C A) = Submodule.pi Set.univ (actual s M C A) := by
  ext x
  rw [mem_ker,coverParts,components_zero]
  constructor
  · intro h i _
    exact (integral_iff s M C i (A.localBasis i (x i))).mpr (h i)
  · intro h i
    exact (integral_iff s M C i (A.localBasis i (x i))).mp (h i trivial)

def onAffine : (J → O s) ≃ₗ[F] Curve.affine (parameter s M C ⊥) :=
  A.basis.trans (affineEquiv s M C ⊥)

theorem branchEquiv_diagonal (x : J → O s) (i : s.I) (b : C.Branches ⊥ i) :
    branchEquiv s M C A i (localize s J x i) b =
      (poles s M C ⟨i,b⟩).loc (onAffine s M C A x).val := by
  let g := C.modelProduct ⊥ i (concrete s M i)
  exact congrFun (congrArg g (A.chart i x)) b

theorem coverParts_diagonal (x : J → O s) :
    coverParts s M C A (localize s J x) = principal s M C (onAffine s M C A x) :=
  funext fun j => congrArg (poles s M C j).part (branchEquiv_diagonal s M C A x j.1 j.2)

theorem actualEuler [Fintype J] {a : ℤ}
    (h : Rel (Submodule.pi Set.univ (actual s M C A)) (ker (baseParts s J)) a) :
    Euler (principal s M C) (Fintype.card J * (g₀ : ℤ) + a) := by
  rw [← ker_coverParts] at h
  have he := change (baseParts_surj s J) (coverParts_onto s M C A) h (baseEuler s J)
  exact he.transfer (principal s M C) (onAffine s M C A).toLinearMap
    (onAffine s M C A).bijective (LinearEquiv.refl _ _) (coverParts_diagonal s M C A)

end
end UnitDistance.Ihara.Genus
