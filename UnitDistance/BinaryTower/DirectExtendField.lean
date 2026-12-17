module

public import UnitDistance.BinaryTower.DirectCollect

@[expose] public section

/-! Augmentation powers commute with extending the binary coefficient
field. In particular nilpotence holds after extension. -/
namespace UnitDistance.BinaryTower.DirectGrowth
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open GroupAugmentation
open TenGrowth (k)
noncomputable section
namespace ExtendField

variable {K G : Type} [Field K] [Group G] [Algebra k K]

def includeK (K G : Type) [Field K] [Group G] [Algebra k K] : A k G →ₐ[k] A K G :=
  MonoidAlgebra.lift k _ _ (MonoidAlgebra.of K G)

theorem delta_map (g : G) : includeK K G (delta k g) = delta K g := by
  simp [includeK,delta]

theorem aug (a : A k G) : augmentation K G (includeK K G a) =
    algebraMap k K (augmentation k G a) := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    change augmentation K G (includeK K G (delta k g)) = algebraMap k K (augmentation k G (delta k g))
    rw [delta_map,augmentation_delta,augmentation_delta,map_one]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | smul c x hx =>
    rcases (by decide : ∀ c : k, c=0 ∨ c=1) c with rfl|rfl <;> simp [hx]

theorem lift_mem {a : A k G} {n : ℕ} (ha : a ∈ power k G n) :
    includeK K G a ∈ power K G n := by
  induction n generalizing a with
  | zero => trivial
  | succ n ih =>
    rw [power] at ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨x,hx,z,hz,rfl⟩ := ha
      rw [map_mul]
      exact mul_mem_succ K G (ih hx) (by rw [aug,hz,map_zero])
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c a _ ha =>
      rcases (by decide : ∀ c : k, c=0 ∨ c=1) c with rfl|rfl <;> simp [ha]

def extended (K G : Type) [Field K] [Group G] [Algebra k K] (n : ℕ) :=
  Submodule.span K ((includeK K G) '' (power k G n : Set (A k G)))

theorem differences (z : A K G) : z - augmentation K G z • 1 ∈ extended K G 1 := by
  induction z using MonoidAlgebra.induction_on with
  | of g =>
    change delta K g - augmentation K G (delta K g) • 1 ∈ _
    rw [augmentation_delta,one_smul]
    apply Submodule.subset_span
    exact ⟨delta k g-1,by
      change delta k g - 1 ∈ power k G 1
      rw [power_one]; exact LinearMap.mem_ker.mpr (by simp),by rw [map_sub,delta_map,map_one]⟩
  | add x y hx hy =>
    rw [map_add,add_smul,add_sub_add_comm]
    exact Submodule.add_mem _ hx hy
  | smul r x hx =>
    rw [map_smul,smul_assoc,← smul_sub]
    exact Submodule.smul_mem _ _ hx

theorem extend_mul {a b : A K G} {n : ℕ} (ha : a ∈ extended K G n)
    (hb : b ∈ extended K G 1) : a*b ∈ extended K G (n+1) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨x,hx,rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨z,hz,rfl⟩ := hb
      exact Submodule.subset_span ⟨x*z,mul_mem_add k G hx hz,map_mul _ _ _⟩
    | zero => simp
    | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul _ _ _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
  | zero => simp
  | add _ _ _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

theorem full (n : ℕ) : power K G n = extended K G n := by
  apply le_antisymm _ (Submodule.span_le.mpr (by
    rintro _ ⟨x,hx,rfl⟩
    exact lift_mem hx))
  induction n with
  | zero =>
    intro x hx
    clear hx
    induction x using MonoidAlgebra.induction_on with
    | of g => exact Submodule.subset_span ⟨delta k g,by trivial,delta_map g⟩
    | add _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul _ _ hx => exact Submodule.smul_mem _ _ hx
  | succ n ih =>
    rw [power]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,z,hz,rfl⟩
    exact extend_mul (ih hx) (by simpa [hz] using differences z)

theorem nilpotent [Finite G] (h : IsPGroup 2 G) :
    power K G (Nat.card G) = ⊥ := by
  rw [full,extended,show power k G (Nat.card G) = ⊥ from power_card_eq_bot G 2 h]
  simp

end ExtendField
end

end UnitDistance.BinaryTower.DirectGrowth
