module

public import UnitDistance.BinaryTower.GroupPrice
public import UnitDistance.BinaryTower.DirectTail
public import UnitDistance.BinaryTower.CoinFiveRank
public import UnitDistance.BinaryTower.CoinFiveTail

@[expose] public section

/-!
# The direct group inequality

Put three redundant generators in the left subspace. The corresponding
3t cancels the change in the boundary. Six independent columns of the
shared row suffice after rounding the two local prices upward.
-/
namespace UnitDistance.BinaryTower.DirectGrowth
open GroupAugmentation Involutions
open TenGrowth (k layer)
open SixGrowth (V W cost hilbert boundary Independent row positive Character
  row_mark Mark row_delayed tests common_bound charge cost_sup cost_add cost_mono
  deep_le mass_identity)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

variable {G A : Type} [Group G] [Group A] [Fintype G]

def tD : ℚ := 2091/10000
def directPlan : Plan := ⟨tD,28,41,by decide +kernel,by decide +kernel⟩

def A8 : ℚ := 37821252/100000000
def A10 : ℚ := 47508473/100000000
def dependence (r : ℕ) := tD^2*(1-(tD/(1+tD))^r)
def budget (r : ℕ) : ℚ := 1-9*tD+2*tD^2/(1+tD)+A8+A10-dependence r

theorem six : -(15/10^7) < budget 6 ∧ budget 6 < -(14/10^7) := by
  norm_num [budget,A8,A10,dependence,tD]

theorem five : 4/10^6 < budget 5 ∧ budget 5 < 5/10^6 := by
  norm_num [budget,A8,A10,dependence,tD]

theorem four : 0 < budget 4 := by
  norm_num [budget,A8,A10,dependence,tD]

theorem three : 0 < budget 3 := by
  norm_num [budget,A8,A10,dependence,tD]

theorem negative :
    (1:ℝ) - 9*(tD:ℝ) + 2*(tD:ℝ)^2/(1+tD) +
      A8 + A10 - (dependence 6:ℝ) < -(14/10^7) := by
  have h := (Rat.cast_lt (K := ℝ)).mpr six.2
  unfold budget at h
  push_cast at h
  exact h

structure Rows (G : Type) [Group G] [Fintype G] (n M : ℕ) where
  generators : Fin 12 → G
  span : Subgroup.closure (Set.range generators) = ⊤
  group : IsPGroup 2 G
  quadratic : ∃ v : Fin 9 → G, Nonempty (CoinFive.Rows v 8)
  full : Nat.card G ≤ M
  depth : n ≤ M
  a : Submodule k (V G)
  b : Submodule k (V G)
  ma : cost directPlan (W G) a M ≤ ((A8:ℝ)+3*tD) * hilbert directPlan G M
  mb : cost directPlan (W G) b M ≤ (A10:ℝ) * hilbert directPlan G M
  marks : Fin 2 → V G
  delayed : ∀ i, positive (marks i)
  killed : ∀ i, ∃ (χ : Character G) (g : G), χ.val g = 1 ∧
    ∀ j, (delta k g-1)*marks i j = 0
  common : V G
  starts : positive common
  indices : ℕ → Fin 12
  sharedColumns : Independent (common ∘ indices) 6
  left : LinearMap.range (row common) ≤ a
  right : LinearMap.range (row common) ≤ b
  cover : LinearMap.ker (boundary generators) ≤ (a ⊔ (b)) ⊔
    (⨆ i, LinearMap.range (row (marks i))) ⊔ W G n

variable {n M : ℕ} (D : Rows G n M)
include D

theorem paid_marks :
    cost directPlan (W G) (⨆ i, LinearMap.range (row (D.marks i))) M ≤
      2*(tD:ℝ)^2/(1+tD)*hilbert directPlan G M := by
  have h (i : Fin 2) : Mark (row (D.marks i)) := by
    obtain ⟨χ,g,hχ,hg⟩ := D.killed i
    exact row_mark (D.delayed i) χ g hχ hg
  have hm := charge directPlan h M
  rw [Nat.cast_ofNat] at hm
  exact hm

theorem paid_common :
    (dependence 6:ℝ)*hilbert directPlan G M ≤
      cost directPlan (W G) (LinearMap.range (row D.common)) M := by
  have ht : tests (row D.common) (D.common ∘ D.indices) 6 :=
    fun i _ => ⟨D.indices i,fun _ => rfl⟩
  exact common_bound directPlan ht (row_delayed D.starts) D.sharedColumns D.group D.full

theorem tail_ge_one : 1 ≤ CoinFive.tail G n M := by
  let J := ⨆ i, LinearMap.range (row (D.marks i))
  have hH : 0 ≤ hilbert directPlan G M := by
    have ht : 0 < (directPlan.t:ℝ) := (Rat.cast_pos (K:=ℝ)).mpr directPlan.pos
    unfold hilbert
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  have ht : SixGrowth.residual directPlan G n M = CoinFive.tail G n M := by
    have he : (directPlan.t:ℝ) = CoinFive.T := by norm_num [directPlan,tD,CoinFive.T]
    unfold CoinFive.tail SixGrowth.residual
    rw [he]
    rfl
  rw [← ht]
  by_contra! hf
  have hw := mul_le_mul_of_nonneg_right negative.le hH
  have hu := cost_mono directPlan (W G) D.cover M
  have hc := cost_mono directPlan (W G) (le_inf D.left D.right) M
  have hx := mass_identity directPlan D.generators D.span D.group D.full
  have hd := deep_le directPlan G D.depth
  have hp := cost_sup directPlan (W G) ((D.a ⊔ D.b) ⊔ J) (W G n) M
  have hq := cost_sup directPlan (W G) (D.a ⊔ D.b) J M
  have hr := cost_add directPlan (W G) D.a D.b M
  change 1 = (1-12*(tD:ℝ))*hilbert directPlan G M +
    cost directPlan (W G) (LinearMap.ker (boundary D.generators)) M at hx
  dsimp only [J] at hp hq
  linarith only [hw,hu,hc,hx,hd,hp,hq,hr,hH,hf,D.ma,D.mb,
    paid_marks D,paid_common D]

def quotientLayer (f : G →* A) (j : A) (i : ℕ) : ℕ :=
  letI := normal f j
  layer (G ⧸ kernel f j) i

theorem many (f : G →* A) (j : A) (hf : Function.Injective f)
    (hj : j*j=1) (hn : ∀ g, ∃ y, f y = j*f g*j)
    (h₁ : quotientLayer f j 1 ≤ 5)
    {m : ℕ} (hm : CoinFive.limit ((m+1)^m) n < 1) : m < (orbit f j).card := by
  by_contra! h
  let _ := normal f j
  let _ := Fintype.ofFinite (G ⧸ kernel f j)
  have hh : Nat.card (QuotientGroup.mk' (kernel f j)).ker ≤ (m+1)^m := by
    rw [QuotientGroup.ker_mk']
    exact (kernel_bound f hj hn hf).trans
      ((Nat.pow_le_pow_left (Nat.add_le_add_right h 1) _).trans
        (Nat.pow_le_pow_right (by omega) h))
  obtain ⟨v,⟨hv⟩⟩ := D.quadratic
  have h₂ : layer (G ⧸ kernel f j) 2 ≤ 21 :=
    (hv.project (QuotientGroup.mk' (kernel f j)) (QuotientGroup.mk'_surjective _)).second h₁
  exact hm.not_ge ((tail_ge_one D).trans (CoinFive.small_tail (QuotientGroup.mk' (kernel f j))
    (QuotientGroup.mk'_surjective _) h₁ h₂ hh n M))

end
end UnitDistance.BinaryTower.DirectGrowth
