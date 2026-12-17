module

public import UnitDistance.BinaryTower.GroupSpan
public import UnitDistance.GroupAugmentationGenerators
public import UnitDistance.BinaryTower.MatrixProjection

@[expose] public section

/-! Every truncated dimension of the crossed target is bounded by
the corresponding truncated dimension of the actual Galois group. -/
namespace UnitDistance.BinaryTower.Presentation
open Module Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

open GroupAugmentation
open Slope (Weights)
open Slope.Coordinates (extSpace ext_mul base_mem)

variable {J : Type} [Fintype J] [DecidableEq J]
    {R : Type} [Ring R] [Algebra k R] (ρ : R →+* Matrix J J k)
    {E : Type} [Field E] [CharP E 2]
    {P : Type} [Group P] (π : P →* Matrix J J E)
    {W : ℕ → AddSubgroup R} {x : ℕ → R}

theorem degree_one (g : Weights W x) {u a : Matrix J J E}
    (hu : u-1 ∈ extSpace E (scalar ρ E) (W 1))
    (ha : a-1 ∈ extSpace E (scalar ρ E) (W 1)) (n : ℕ) :
    a * u^n - 1 ∈ extSpace E (scalar ρ E) (W 1) := by
  let T := extSpace E (scalar ρ E) (W 1)
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    have hh : extSpace E (scalar ρ E) (W (1+1)) ≤ T :=
      Submodule.span_mono (Set.image_mono (g.anti (by decide)))
    have ht := T.add_mem (T.add_mem (hh (ext_mul (scalar ρ E) g ih hu)) ih) hu
    rw [pow_succ,← mul_assoc]
    rw [sub_mul,mul_sub,one_mul,mul_one] at ht
    convert ht using 1
    abel

theorem filtered [Algebra k E]
    (g : Weights W x) (hπ : ∀ a, π a - 1 ∈ extSpace E (scalar ρ E) (W 1))
    (n : ℕ) : ∀ a ∈ power k P n, binaryImage π a ∈ extSpace E (scalar ρ E) (W n) := by
  induction n with
  | zero =>
    intro a ha
    clear ha
    have hd : extSpace E (scalar ρ E) (W 1) ≤ extSpace E (scalar ρ E) (W 0) :=
      Submodule.span_mono (Set.image_mono (g.anti (by decide)))
    have he : (1:Matrix J J E) ∈ extSpace E (scalar ρ E) (W 0) := by
      rw [← map_one (scalar ρ E)]
      exact base_mem _ _ g.unit
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | single a c =>
      rcases (by decide : ∀ c : k, c=0 ∨ c=1) c with rfl|rfl
      · simp
      · rw [show MonoidAlgebra.single a (1:k) = delta k a from rfl,on_generator]
        simpa only [sub_add_cancel] using Submodule.add_mem _ (hd (hπ a)) he
  | succ n ih =>
    rw [power_succ_eq_generatorImage k P (id : P → P) (by simp [Subgroup.closure_univ])]
    intro a ha
    let T := extSpace E (scalar ρ E) (W (n+1))
    have hs : generatorImage k P id n ≤
        (T.restrictScalars k).comap (binaryImage π).toLinearMap := by
      apply iSup_le
      intro u
      rintro _ ⟨z,hz,rfl⟩
      change binaryImage π (z*(delta k u-1)) ∈ T
      rw [map_mul,map_sub,on_generator,map_one]
      exact ext_mul (scalar ρ E) g (ih z hz) (hπ u)
    exact hs ha

theorem rank [Fintype P] [FiniteDimensional k R]
    (hρ : Function.Injective ρ) (g : Weights W x) (hgen : ∀ a, scalar ρ E a ∈ closure (E:=E) π)
    (hπ : ∀ a, π a - 1 ∈ extSpace E (scalar ρ E) (W 1))
    (U : Submodule k R) (n : ℕ) (hU : U.toAddSubgroup = W n) :
    finrank k (R ⧸ U) ≤ finrank k (A k P) - finrank k (power k P n) := by
  let : Algebra k E := ZMod.algebra _ _
  let T := extSpace E (scalar ρ E) U.toAddSubgroup
  let d := finrank k (R ⧸ U)
  let b := Module.finBasis k (R ⧸ U)
  choose a ha using fun i : Fin d => U.mkQ_surjective (b i)
  have hu : (fun i => U.mkQ (a i)) = b := funext ha
  have hi := independent ρ E hρ U a (by rw [hu]; exact b.linearIndependent)
  have hm := finrank_span_eq_card hi
  rw [Fintype.card_fin] at hm
  have hs : Submodule.span E (Set.range fun i => T.mkQ (scalar ρ E (a i))) ≤
      (closure (E:=E) π).toSubmodule.map T.mkQ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,hgen _,rfl⟩
  have hp : ∀ a ∈ power k P n, binaryImage π a ∈ T := by
    unfold T
    rw [hU]
    exact filtered ρ π g hπ n
  exact hm.symm.le.trans ((Submodule.finrank_mono hs).trans (span_bound π T n hp))

end
end UnitDistance.BinaryTower.Presentation
