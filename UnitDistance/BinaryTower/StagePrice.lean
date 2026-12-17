module

public import UnitDistance.BinaryTower.UniformTail

@[expose] public section

/-!
# From a local row estimate to large conjugation orbits

Only finite quotients are used. A single truncation depth works for
every field with at most m conjugates. No passage to an infinite
Hilbert series or limiting coefficients is needed.
-/
namespace UnitDistance.BinaryTower.SixGrowth
open GroupAugmentation Involutions Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

def H (G : Type) [Group G] (M : ℕ) :=
  ∑ i ∈ range M, (layer G i : ℝ)*T^i

theorem H_nonneg (G : Type) [Group G] (M : ℕ) : 0 ≤ H G M := by
  have h := pos
  exact sum_nonneg (fun _ _ => by positivity)

structure RowBounds (G : Type) [Group G] (n M : ℕ) (c d e cyclic common : ℝ) : Prop where
  first : c ≤ (priceC:ℝ)*H G M
  second : d ≤ (priceD:ℝ)*H G M
  pair : e ≤ 2*(priceE:ℝ)*H G M
  marks : cyclic ≤ 6*T^2/(1+T)*H G M
  shared : (Six.dependence 4:ℝ)*H G M ≤ common
  cover : 1 ≤ (1 - 12*T)*H G M + c+d+e+cyclic-common + tail G n M

def Priced (G : Type) [Group G] (n : ℕ) :=
  ∃ M c d e cyclic common, RowBounds G n M c d e cyclic common

theorem tail_ge_one {G : Type} [Group G] {n : ℕ} (h : Priced G n) :
    ∃ M, 1 ≤ tail G n M := by
  obtain ⟨M,c,d,e,u,v,hr⟩ := h
  refine ⟨M,le_of_not_gt fun hl => ?_⟩
  exact (Six.obstruction _ _ _ _ _ _ _ (H_nonneg G M) hr.first hr.second hr.pair
    hr.marks hr.shared hl).not_ge hr.cover

variable {G A : Type} [Group G] [Group A] [Fintype G]

theorem many (f : G →* A) (j : A) (hf : Function.Injective f)
    (hj : j*j=1) (hn : ∀ g, ∃ y, f y = j*f g*j) (p : Pairs f j)
    {m n : ℕ} (hm : limit m n < 1) (h : Priced G n) :
    m < (orbit f j).card := by
  obtain ⟨M,hM⟩ := tail_ge_one h
  exact lt_of_not_ge fun hu => hm.not_ge (hM.trans (small_tail f j hf hj hn p hu _ _))

end
end UnitDistance.BinaryTower.SixGrowth
