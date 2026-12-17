module

public import UnitDistance.BinaryTower.CyclingSignal
public import Mathlib.GroupTheory.PGroup

@[expose] public section

/-! Linear observations of the specialized representations extend to greater depths, and the constant function is a linear observation. -/
namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open scoped TensorProduct Classical
open Slope Slope.Weights Slope.Fusion Module Finset
noncomputable section
variable {M K T : Type} [Field M] [Algebra k M] [Field K] [Field T]
    {d L m n r s : ℕ} {C : Cut}
    {e : PowerSeries k →+* K} {i : T →+* K} {v w : T →+* M}

abbrev alphabet (d : ℕ) (C : Cut) (m r : ℕ) := orbit (2^r) (letters d C m (2^r))
abbrev tick (d : ℕ) (C : Cut) (m r : ℕ) := clock (letters d C m (2^r))
abbrev Space (M : Type) [Field M] [Algebra k M] (d : ℕ) (C : Cut) (m r : ℕ) :=
  Ext M (D d C m (2^r))

theorem reduction (d : ℕ) (C : Cut) (hm : 0 < m) (hle : m ≤ n) (hr : m < 2^r) :
    ∃ φ : D d C n (2^r) →ₐ[k] D d C m (2^r),
      φ ∘ alphabet d C n r = alphabet d C m r ∧ φ (tick d C n r) = tick d C m r ∧
      (∀ j, φ (letters d C n (2^r) j) = letters d C m (2^r) j) ∧
      Function.Surjective φ := by
  obtain ⟨φ,hφ,_,hs⟩ := reduce d C hm hle hr hr
  refine ⟨φ,?_,?_,hφ,hs⟩
  · have he : φ.toRingHom ∘ letters d C n (2^r) = letters d C m (2^r) := funext hφ
    exact (mapped φ.toRingHom _).trans (by rw [he])
  · rw [tick,clock,map_add,map_one,hφ]; rfl

theorem scalar (d : ℕ) (C : Cut) (r : ℕ) (hm : 0 < m) :
    ∃ φ : D d C m (2^r) →ₐ[k] k, ∀ j, φ (letters d C m (2^r) j) = 0 := by
  apply lift _ (fun _ => 0)
  intro a ha
  have hh : a ∈ level X 1 := down X (by decide : 1 ≤ 2) (all_quad d C _ hm ha)
  clear ha
  induction hh using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨u,hu,rfl⟩ := ha
    rw [eval_word]
    cases u with
    | nil => simp at hu
    | cons i l => rw [cons,zero_mul]
  | zero => rw [map_zero]
  | add _ _ _ _ h h' => rw [map_add,h,h',zero_add]
  | smul c _ _ h => rw [map_smul,h,smul_zero]

theorem one_test (M : Type) [Field M] [Algebra k M] (d : ℕ) (C : Cut) (r : ℕ)
    (hm : 0 < m) :
    ∃ ℓ : Space M d C m r →ₐ[M] M,
      ∀ j, ℓ (coeR M _ (letters d C m (2^r) j)) = 0 := by
  obtain ⟨φ,hφ⟩ := scalar d C r hm
  let ψ := (Algebra.ofId k M).comp φ
  let ℓ := Algebra.TensorProduct.lift (AlgHom.id M M) ψ (fun _ _ => Commute.all _ _)
  refine ⟨ℓ,fun j => ?_⟩
  change ℓ ((1:M) ⊗ₜ[k] letters d C m (2^r) j) = 0
  simp [ℓ,ψ,Algebra.TensorProduct.lift_tmul,hφ]

omit [Algebra k M] in
theorem test_group [CharP M 2] {A H : Type} [Ring A] [Algebra M A] [Group H]
    (ℓ : A →ₐ[M] M) (π : H →* A) (hh : IsPGroup 2 H) (g : H) :
    ℓ (π g) = 1 := by
  obtain ⟨n,hn⟩ := hh g
  apply iterateFrobenius_inj M 2 n
  rw [map_one,iterateFrobenius_def,← map_pow,← map_pow,hn,map_one,map_one]

end

end UnitDistance.BinaryTower.Presentation.Cycling
