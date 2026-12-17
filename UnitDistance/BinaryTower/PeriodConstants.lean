module

public import UnitDistance.BinaryTower.ConjugateAction
public import Mathlib.GroupTheory.PGroup

@[expose] public section

/-! Doubling the period at most doubles the exponent on constants.
The normal closure has 2-power exponent once all the roots of
X^64-X in it are already fixed by the base. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates
open PowerSeries Weights IntermediateField
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

variable {F M : Type*} [Field F] [Field M] [Algebra F M] [CharP M 2]
    {N : ℕ} (σ : M ≃ₐ[F] M)

theorem twice_constants (h : fixesRoots σ N) : fixesRoots (σ^2) (N*2) := by
  intro z hz
  let y := z^(2^N)
  have he : y^(2^N) = z := by
    rw [show y=z^(2^N) from rfl,← pow_mul,← pow_add,← mul_two]
    exact hz
  have hs := h (z+y) (by
    rw [add_pow_char_pow (p:=2) (n:=N),he,add_comm])
  have hp := h (z*y) (by rw [mul_pow,he,mul_comm])
  rw [map_add] at hs
  rw [map_mul] at hp
  have hd : (σ z-z)*(σ z-y)=0 := by linear_combination (σ z)*hs - hp
  rw [pow_two,AlgEquiv.mul_apply]
  rcases mul_eq_zero.mp hd with ha|ha
  · rw [sub_eq_zero.mp ha,sub_eq_zero.mp ha]
  rw [sub_eq_zero.mp ha] at hs ⊢
  exact add_left_cancel (hs.trans (add_comm _ _))

theorem constants (h : fixesRoots σ 6) (r : ℕ) : fixesRoots (σ^(2^r)) (6*2^r) := by
  induction r with
  | zero => simpa
  | succ r ih =>
    rw [pow_succ,← mul_assoc,pow_mul]
    exact twice_constants _ ih

variable {D : Type*} [Field D] [Algebra F D]

theorem closure_ext (τ : (normalClosure F D M) ≃ₐ[F] (normalClosure F D M))
    (h : ∀ v : D →ₐ[F] (normalClosure F D M), ∀ a, τ (v a) = v a) : τ = 1 := by
  let S := normalClosure F D M
  let q : S →ₐ[F] S := AlgHom.id _ _
  have he : S ≤ equalField S τ.toAlgHom q := by
    apply normalClosure_le_iff.mpr
    intro f x hx
    obtain ⟨a,rfl⟩ := hx
    have hl (z : D) : f z ∈ S := f.fieldRange_le_normalClosure ⟨z,rfl⟩
    exact (equal_iff S τ.toAlgHom q (hl a)).mpr (h (f.codRestrict S.toSubalgebra hl) a)
  apply AlgEquiv.ext
  intro z
  exact (equal_iff S τ.toAlgHom q z.property).mp (he z.property)

variable {K : Type*} [Field K] [Algebra F K] [CharP K 2] [CharP F 2]
    (e : PowerSeries k →+* K) {R : Type*} [Ring R] [CharP R 2]
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {L : ℕ}

theorem power_group (r : ℕ)
    (hX : e X ∈ (⊥ : IntermediateField F K)) (h₀ : W 0 = ⊤)
    (hl : W (L+1) = ⊥) (g : Weights W x) (hx : ∀ i, x (i+6*2^r) = x i)
    (hc : ∀ τ : Gal((normalClosure F (field F e x (6*2^r)) M)/F), fixesRoots τ 6) :
    IsPGroup 2 Gal((normalClosure F (field F e x (6*2^r)) M)/F) := by
  let S := normalClosure F (field F e x (6*2^r)) M
  letI : CharP S 2 := charP_of_injective_ringHom (algebraMap F S).injective 2
  refine isPGroup_iff_pow_pow_eq_one.mpr (fun τ => ⟨r+(L+1),?_⟩)
  rw [pow_add,pow_mul]
  apply closure_ext
  exact fun v a => fix_field _ e (constants τ (hc τ) r) hX h₀ hl
    (by positivity) g hx v a

end
end UnitDistance.BinaryTower.Slope.Coordinates
