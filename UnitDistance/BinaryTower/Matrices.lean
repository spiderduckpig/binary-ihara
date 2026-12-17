module

public import UnitDistance.BinaryTower.Monodromy
public import Mathlib.Data.Matrix.Basic

@[expose] public section

/-! Entrywise action in a regular matrix representation supplies
the two compatible endomorphisms of the scalar extension. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates.Cross
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

variable {R : Type*} [Ring R] {J : Type*} [Fintype J] [DecidableEq J]
    {M K₀ : Type*} [Field M] [CharP M 2] [Field K₀] [Algebra K₀ M] {N : ℕ}

def extend (M : Type*) [Field M] [CharP M 2] :
    Matrix J J k →+* Matrix J J M :=
  (ZMod.castHom (by decide : 2 ∣ 2) M).mapMatrix

def squareMap (M : Type*) [Field M] [CharP M 2] :
    Matrix J J M →+* Matrix J J M := (frobenius M 2).mapMatrix

theorem iterate_entry (a : Matrix J J M) (d : ℕ) (i j : J) :
    (squareMap M)^[d] a i j = a i j ^ (2^d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    change ((squareMap M)^[d] a i j)^2 = _
    rw [ih,← pow_mul,pow_succ]

theorem ground_map (f : M →+* M) (a : Matrix J J k) (c : M) :
    f.mapMatrix (c • extend M a) = f c • extend M a := by
  ext i j
  change f (c * (ZMod.castHom (by decide : 2 ∣ 2) M) (a i j)) =
    f c * (ZMod.castHom (by decide : 2 ∣ 2) M) (a i j)
  rcases binary (a i j) with h|h <;> simp [h]

def matrices (ρ : R →+* Matrix J J k) (u : Matrix J J k) (n : Gal(M/K₀) → ℕ)
    (hn : ∀ σ : Gal(M/K₀), ∀ a : M, a^(2^N) = a → σ a = a^(2^(6*n σ))) :
    Actions ((extend M).comp ρ) (extend M u) n N where
  Φ := squareMap M
  α σ := σ.toRingEquiv.toRingHom.mapMatrix
  sq c r := ground_map (frobenius M 2) (ρ r) c
  gen := by simpa [squareMap] using ground_map (frobenius M 2) u 1
  scalars σ c r := ground_map σ.toRingEquiv.toRingHom (ρ r) c
  one _ := rfl
  mul _ _ _ := rfl
  fixed σ a h := by
    apply Matrix.ext
    intro i j
    have hh : (squareMap M)^[N] a i j = a i j := congrArg (fun y : Matrix J J M => y i j) h
    change σ (a i j) = (squareMap M)^[6 * n σ] a i j
    rw [iterate_entry] at hh ⊢
    exact hn σ _ hh

end
end UnitDistance.BinaryTower.Slope.Coordinates.Cross
