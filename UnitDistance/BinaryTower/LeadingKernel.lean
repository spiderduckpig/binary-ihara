module

public import UnitDistance.BinaryTower.CycleCover

@[expose] public section

/-! Leading right annihilators of independent linear entries.
The dual character derivative embeds the next kernel layer in
the complement of the current kernel, without choosing a PBW basis. -/
namespace UnitDistance.BinaryTower.SixGrowth
open Module GroupAugmentation LinearMap
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
variable {G : Type} [Group G] [Fintype G]

structure Independent (a : ℕ → A k G) (r : ℕ) : Prop where
  positive : ∀ i < r, augmentation k G (a i) = 0
  dual : ∀ j < r, ∃ χ : Character G,
    augmentation k G (χ.D (a j)) = 1 ∧ ∀ i < j, augmentation k G (χ.D (a i)) = 0

def ann (a : ℕ → A k G) (j n : ℕ) : Submodule k (A k G) where
  carrier := {x | x ∈ power k G n ∧ ∀ i < j, x*a i ∈ power k G (n+2)}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,hu⟩ ⟨hy,hv⟩
    refine ⟨Submodule.add_mem _ hx hy,fun i hi => ?_⟩
    rw [add_mul]; exact Submodule.add_mem _ (hu i hi) (hv i hi)
  smul_mem' := by
    rintro b x ⟨hx,hu⟩
    refine ⟨Submodule.smul_mem _ _ hx,fun i hi => ?_⟩
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ (hu i hi)

variable {a : ℕ → A k G} {r j n : ℕ}

theorem nest (a : ℕ → A k G) (j n : ℕ) : ann a (j+1) n ≤ ann a j n :=
  fun _ hx => ⟨hx.1,fun i hi => hx.2 i (Nat.lt_succ_of_lt hi)⟩

theorem inside (h : Independent a r) (hj : j ≤ r) (n : ℕ) :
    power k G (n+1) ≤ ann a j n :=
  fun x hx => ⟨power_succ_le k G n hx,fun i hi =>
    mul_mem_succ k G hx (h.positive i (hi.trans_le hj))⟩

theorem injection (h : Independent a r) (hj : j < r) (n : ℕ) :
    ∃ χ : Character G, (∀ x ∈ ann a (j+1) (n+1), χ.D x ∈ ann a j n) ∧
      ∀ x ∈ ann a (j+1) (n+1), χ.D x ∈ ann a (j+1) n → x ∈ power k G (n+2) := by
  obtain ⟨χ,hχ,ht⟩ := h.dual j hj
  have he {x : A k G} (hx : x ∈ ann a (j+1) (n+1)) (i : ℕ) (hi : i < j+1) :
      χ.D x*a i + x*χ.D (a i) ∈ power k G (n+2) := by
    rw [← χ.leibniz]
    exact χ.lowers _ (hx.2 i hi)
  refine ⟨χ,?_,?_⟩
  · intro x hx
    refine ⟨χ.lowers n hx.1,fun i hi => ?_⟩
    have hu := (power k G (n+2)).sub_mem (he hx i (by omega))
      (mul_mem_succ k G hx.1 (ht i hi))
    rwa [add_sub_cancel_right] at hu
  · intro x hx hh
    have hu := (power k G (n+2)).sub_mem (he hx j (by omega)) (hh.2 j (by omega))
    rw [add_sub_cancel_left] at hu
    have hl : augmentation k G (χ.D (a j)-1) = 0 := by rw [map_sub,map_one,hχ,sub_self]
    have hv := (power k G (n+2)).sub_mem hu (mul_mem_succ k G hx.1 hl)
    rwa [mul_sub,mul_one,sub_sub_cancel] at hv

end
end UnitDistance.BinaryTower.SixGrowth
