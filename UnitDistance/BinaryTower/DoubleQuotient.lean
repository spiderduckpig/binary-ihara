module

public import UnitDistance.BinaryTower.DoubleDegree

@[expose] public section

/-! The truncated tensor product. A form of bidegree (a,b) descends
when the cutoff is at least a+b. -/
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

variable (hw : level x 0 = ⊤)

def congr (hw : level x 0 = ⊤) (L : ℕ) : RingCon (R ⊗[k] R) :=
  (TwoSidedIdeal.mk' (raw x (L+1)) (Submodule.zero_mem _) (Submodule.add_mem _)
    (Submodule.neg_mem _) (fun {a b} h => by
      have he := mult (full hw a) (show b ∈ raw x (L+1) from h)
      rw [zero_add] at he; exact he)
    (fun {a b} h => by
      have he := mult (show a ∈ raw x (L+1) from h) (full hw b)
      rw [add_zero] at he; exact he)).ringCon

abbrev T (hw : level x 0 = ⊤) (L : ℕ) := (congr hw L).Quotient

def π (hw : level x 0 = ⊤) (L : ℕ) : R ⊗[k] R →ₐ[k] T hw L := (congr hw L).mkₐ k

def W (hw : level x 0 = ⊤) (L n : ℕ) : Submodule k (T hw L) :=
  (raw x n).map (π hw L).toLinearMap

theorem onto (L : ℕ) : Function.Surjective (π hw L) := (congr hw L).mk'_surjective

theorem same {a b : R ⊗[k] R} : π hw L a = π hw L b ↔ a-b ∈ raw x (L+1) :=
  (congr hw L).eq

theorem last (L : ℕ) : W hw L (L+1) = ⊥ := by
  apply bot_unique
  rintro _ ⟨z,hz,rfl⟩
  change π hw L z = 0
  rw [← map_zero (π hw L),same,sub_zero]
  exact hz

theorem image {a : R ⊗[k] R} (ha : a ∈ raw x n) : π hw L a ∈ W hw L n := ⟨a,ha,rfl⟩

theorem downW (L : ℕ) : Antitone (W hw L) :=
  fun _ _ h => Submodule.map_mono (anti x h)

theorem prod {a b : T hw L} (ha : a ∈ W hw L i) (hb : b ∈ W hw L j) :
    a*b ∈ W hw L (i+j) := by
  obtain ⟨c,hc,rfl⟩ := ha
  obtain ⟨d,hd,rfl⟩ := hb
  change π hw L c * π hw L d ∈ _
  rw [← map_mul]
  exact image hw (mult hc hd)

theorem push {u : R ⊗[k] R →ₗ[k] k} (hu : raw x (L+1) ≤ LinearMap.ker u) :
    ∃ f : T hw L →ₗ[k] k, ∀ z, f (π hw L z) = u z := by
  choose s hs using onto hw L
  let f := u ∘ s
  have h (z : R ⊗[k] R) : f (π hw L z) = u z := by
    have he := LinearMap.mem_ker.mp (hu ((same hw).mp (hs (π hw L z))))
    rw [map_sub,sub_eq_zero] at he
    exact he
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_ },h⟩
  · intro a b
    obtain ⟨a,rfl⟩ := onto hw L a
    obtain ⟨b,rfl⟩ := onto hw L b
    rw [← map_add,h,h,h,map_add]
  · intro c a
    obtain ⟨a,rfl⟩ := onto hw L a
    rw [← map_smul,h,h,map_smul]; rfl

def lft (hw : level x 0 = ⊤) (L : ℕ) : R →ₐ[k] T hw L :=
  (π hw L).comp Algebra.TensorProduct.includeLeft
def rgt (hw : level x 0 = ⊤) (L : ℕ) : R →ₐ[k] T hw L :=
  (π hw L).comp Algebra.TensorProduct.includeRight

theorem tensor (a b : R) :
    lft hw L a * rgt hw L b = π hw L (a ⊗ₜ[k] b) := by
  change π hw L (a ⊗ₜ[k] 1) * π hw L (1 ⊗ₜ[k] b) = _
  rw [← map_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

theorem commute (a b : R) : Commute (lft hw L a) (rgt hw L b) := by
  unfold Commute SemiconjBy
  rw [tensor]
  change _ = π hw L (1 ⊗ₜ[k] b) * π hw L (a ⊗ₜ[k] 1)
  rw [← map_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

theorem forms {f g : R →ₗ[k] k} (hf : level x (i+1) ≤ LinearMap.ker f)
    (hg : level x (j+1) ≤ LinearMap.ker g) (hl : i+j ≤ L) :
    ∃ u : T hw L →ₗ[k] k, W hw L (i+j+1) ≤ LinearMap.ker u ∧
      ∀ a b, u (lft hw L a * rgt hw L b) = f a * g b := by
  obtain ⟨u,hu⟩ := push hw ((anti x (Nat.succ_le_succ hl)).trans (bound hf hg))
  refine ⟨u,?_,fun a b => by rw [tensor,hu,value]⟩
  rintro _ ⟨z,hz,rfl⟩
  exact (hu z).trans (LinearMap.mem_ker.mp (bound hf hg hz))

end Double

end
end UnitDistance.BinaryTower.Presentation
