module

public import UnitDistance.BinaryTower.CyclingMerge
public import UnitDistance.BinaryTower.DoubleData

@[expose] public section

/-! Place the two copies in their full tensor product. Precision 2m in the source suffices for precision m in both target factors. -/
namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open scoped TensorProduct Classical
open Slope Slope.Weights Slope.Fusion Module Finset
noncomputable section
variable {I R : Type} [Ring R] [Algebra k R] {x : I → R} {m H : ℕ}
open Double
def inL (R : Type) [Ring R] [Algebra k R] : R →ₐ[k] R ⊗[k] R :=
  Algebra.TensorProduct.includeLeft
def inR (R : Type) [Ring R] [Algebra k R] : R →ₐ[k] R ⊗[k] R :=
  Algebra.TensorProduct.includeRight

theorem apart (a b : R) : Commute (inL R a) (inR R b) := by
  change (a ⊗ₜ[k] (1:R)) * ((1:R) ⊗ₜ[k] b) = ((1:R) ⊗ₜ[k] b) * (a ⊗ₜ[k] (1:R))
  simp [Algebra.TensorProduct.tmul_mul_tmul]

theorem truncate_raw (h : level x (m+1) = ⊥) : raw x (2*m+1) = ⊥ := by
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro _ ⟨a,b,p,q,ha,hb,ht,rfl⟩
  by_cases hi : m+1 ≤ p
  · have he : a = 0 := by
      have hu := down x hi ha
      rwa [h,Submodule.mem_bot] at hu
    simp [he]
  have he : b = 0 := by
    have hu := down x (show m+1 ≤ q by omega) hb
    rwa [h,Submodule.mem_bot] at hu
  simp [he]

def depth (x : I → R) (n : ℕ) := (raw x n).toAddSubgroup

theorem entire (hx : level x 0 = ⊤) : depth x 0 = ⊤ :=
  top_unique fun v _ => Double.full hx v

theorem cut (h : level x (m+1) = ⊥) : depth x (2*m+1) = ⊥ := by
  rw [depth,truncate_raw h]; rfl

theorem inL_mem {n : ℕ} {a : R} (ha : a ∈ level x n) :
    inL R a ∈ depth x n := simple ha (unit x) le_rfl

theorem inR_mem {n : ℕ} {a : R} (ha : a ∈ level x n) :
    inR R a ∈ depth x n := simple (unit x) ha (by omega)

theorem paired {y : ℕ → R} (g : Weights (fun n => (level x n).toAddSubgroup) y)
    (e : R →ₐ[k] R ⊗[k] R) (he : ∀ a ∈ level x 1, e a ∈ depth x 1) :
    Weights (depth x) (e ∘ y) where
  unit := by
    have h := inL_mem (unit x)
    rwa [map_one] at h
  anti := fun _ _ h => Double.anti x h
  mul := fun ha hb => Double.mult ha hb
  letters := fun j => he _ (g.letters j)

variable (d : ℕ) (C : Cut)

theorem diagonal (hm : 0 < m) {r : ℕ} (hr : m < 2^r) :
    let A := D d C m (2^r)
    let w := orbit (2^r) (letters d C m (2^r))
    let u := clock (letters d C m (2^r))
    ∃ δ : D d C (2*m) (2^r) →ₐ[k] A ⊗[k] A,
      δ ∘ orbit (2^r) (letters d C (2*m) (2^r)) =
        merge (2*m) ((d+1)*2^r) (inL A ∘ w) (inR A ∘ w) ∧
      δ (clock (letters d C (2*m) (2^r))) = inL A u * inR A u := by
  intro A w u
  let : CharP A 2 := char d C _ hm
  obtain ⟨f,_,hu⟩ := Double.aug (B:=constraints d C m (2^r))
    (fun _ h => down X (by decide : 1 ≤ 2) (all_quad d C (2^r) hm h))
  let : Nontrivial (A ⊗[k] A) := by
    refine ⟨1 ⊗ₜ[k] (1:A),0,fun h => ?_⟩
    have eq := congrArg (Double.pair f f) h
    rw [Double.value,hu,mul_one,map_zero] at eq
    exact one_ne_zero eq
  let : CharP (A ⊗[k] A) 2 :=
    charP_of_injective_algebraMap (algebraMap k (A ⊗[k] A)).injective 2
  let x := letters d C m (2^r)
  have g := orb_weight x (2^r)
  have ht : level x (m+1) = ⊥ := terminal d C m (2^r)
  have hn : (level x (m+1)).toAddSubgroup = ⊥ := by rw [ht]; rfl
  have he := longer g hn (equations d C _ _) (show m ≤ 2*m by omega)
  exact fuse d (by positivity) (unit_pow d C hm hr) he
    (paired g (inL A) (fun _ h => inL_mem h))
    (paired g (inR A) (fun _ h => inR_mem h)) (cut ht) apart
    (inL_mem (letter x _)) (inR_mem (letter x _))

end

end UnitDistance.BinaryTower.Presentation.Cycling
