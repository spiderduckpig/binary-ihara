module

public import UnitDistance.BinaryTower.SevenLift
public import Mathlib.RingTheory.TensorProduct.Basic

@[expose] public section

/-! Total degree in a pair of copies of a filtered algebra. -/
namespace UnitDistance.BinaryTower.Presentation
open Module Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Slope (Weights Anchors atScale)
open Slope.Weights (shiftLetters)

open scoped TensorProduct
namespace Double
variable {I : Type} {R : Type} [Ring R] [Algebra k R] {x : I → R}
    {L i j n : ℕ}

def raw (x : I → R) (n : ℕ) : Submodule k (R ⊗[k] R) :=
  Submodule.span k {z | ∃ a b p q, a ∈ level x p ∧ b ∈ level x q ∧
    n ≤ p+q ∧ a ⊗ₜ[k] b = z}

theorem simple {a b : R} (ha : a ∈ level x i) (hb : b ∈ level x j) (h : n ≤ i+j) :
    a ⊗ₜ[k] b ∈ raw x n :=
  Submodule.subset_span ⟨a,b,i,j,ha,hb,h,rfl⟩

theorem anti (x : I → R) : Antitone (raw x) := by
  intro n m h
  apply Submodule.span_mono
  rintro _ ⟨a,b,p,q,ha,hb,h₁,rfl⟩
  exact ⟨a,b,p,q,ha,hb,h.trans h₁,rfl⟩

theorem full (hw : level x 0 = ⊤) (z : R ⊗[k] R) : z ∈ raw x 0 := by
  induction z using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul a b => exact simple (i:=0) (j:=0) (by rw [hw]; trivial) (by rw [hw]; trivial) le_rfl
  | add a b ha hb => exact Submodule.add_mem _ ha hb

theorem mult {a b : R ⊗[k] R} (ha : a ∈ raw x i) (hb : b ∈ raw x j) :
    a*b ∈ raw x (i+j) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨u,v,p,q,hu,hv,ht,rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨s,t,c,d,hs,hd,he,rfl⟩ := hb
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      exact simple (mul hu hs) (mul hv hd) (by omega)
    | zero => simp
    | add b c _ _ hb hc => rw [mul_add]; exact Submodule.add_mem _ hb hc
    | smul c b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hb
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

def pair (f g : R →ₗ[k] k) : R ⊗[k] R →ₗ[k] k :=
  (LinearMap.mul' k k).comp (TensorProduct.map f g)

theorem value (f g : R →ₗ[k] k) (a b : R) :
    pair f g (a ⊗ₜ[k] b) = f a * g b := by
  simp [pair]

theorem bound {f g : R →ₗ[k] k} (hf : level x (i+1) ≤ LinearMap.ker f)
    (hg : level x (j+1) ≤ LinearMap.ker g) :
    raw x (i+j+1) ≤ LinearMap.ker (pair f g) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,b,p,q,ha,hb,h,rfl⟩
  apply LinearMap.mem_ker.mpr
  rw [value]
  by_cases hp : i+1 ≤ p
  · rw [LinearMap.mem_ker.mp (hf (down x hp ha)),zero_mul]
  rw [LinearMap.mem_ker.mp (hg (down x (by omega : j+1 ≤ q) hb)),mul_zero]

end Double

end
end UnitDistance.BinaryTower.Presentation
