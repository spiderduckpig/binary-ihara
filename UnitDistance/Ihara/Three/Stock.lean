module

public import UnitDistance.Ihara.Three.Flags

@[expose] public section

/-!
# Leading coefficients of delayed source vectors

At a prescribed column the witness starts with the given coefficient.
Other columns with the same or higher priority have zero leading term.
The image can vanish to higher order than the source.
-/

namespace UnitDistance.Ihara.Three
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {k B ι I : Type} [Field k] [Ring B] [Algebra k B] [Fintype I]

def Stock (F : Flag k B) (tag a : I → ℕ) (b : I → ι → B) (i : I) (q : ℕ) : Flag k B :=
  fun n => {
    carrier := { z | z ∈ F n ∧
      ∃ v : I → B, (∀ c, v c ∈ F (a i + n - a c)) ∧
        (∀ c, c ≠ i → tag i ≤ tag c → v c ∈ F (a i + n + 1 - a c)) ∧
        v i - z ∈ F (n+1) ∧ ∀ h, (∑ c, v c * b c h) ∈ F (a i + n + q - 1) }
    zero_mem' := by
      refine ⟨Submodule.zero_mem _,fun _ => 0,fun _ => Submodule.zero_mem _,
        fun _ _ _ => Submodule.zero_mem _,by simp,?_⟩
      simp
    add_mem' := by
      rintro x y ⟨hx,v,hv,hv',hi,hr⟩ ⟨hy,w,hw,hw',hj,hs⟩
      refine ⟨Submodule.add_mem _ hx hy,fun c => v c + w c,
        fun c => Submodule.add_mem _ (hv c) (hw c),
        fun c hc ht => Submodule.add_mem _ (hv' c hc ht) (hw' c hc ht),?_,?_⟩
      · rw [add_sub_add_comm]
        exact Submodule.add_mem _ hi hj
      intro h
      simp only [add_mul,sum_add_distrib]
      exact Submodule.add_mem _ (hr h) (hs h)
    smul_mem' := by
      rintro r x ⟨hx,v,hv,hv',hi,hr⟩
      refine ⟨Submodule.smul_mem _ r hx,fun c => r • v c,
        fun c => Submodule.smul_mem _ r (hv c),
        fun c hc ht => Submodule.smul_mem _ r (hv' c hc ht),?_,?_⟩
      · rw [← smul_sub]
        exact Submodule.smul_mem _ r hi
      intro h
      simp only [smul_mul_assoc,← Finset.smul_sum]
      exact Submodule.smul_mem _ r (hr h)
  }

variable {F : Flag k B} {tag a : I → ℕ} {b : I → ι → B} {i : I} {q q' n : ℕ} {z : B}

theorem mem_stock :
    z ∈ Stock F tag a b i q n ↔ z ∈ F n ∧
      ∃ v : I → B, (∀ c, v c ∈ F (a i + n - a c)) ∧
        (∀ c, c ≠ i → tag i ≤ tag c → v c ∈ F (a i + n + 1 - a c)) ∧
        v i - z ∈ F (n+1) ∧ ∀ h, (∑ c, v c * b c h) ∈ F (a i + n + q - 1) := Iff.rfl

theorem stock_valid (hf : Ranks.Filtered F) : Valid F (Stock F tag a b i q) := by
  intro n
  refine ⟨fun z hz => ?_,fun _ h => (mem_stock.mp h).1⟩
  refine mem_stock.mpr ⟨hf.anti (Nat.le_succ _) hz,fun _ => 0,fun _ => Submodule.zero_mem _,
    fun _ _ _ => Submodule.zero_mem _,?_,?_⟩
  · simpa only [zero_sub] using Submodule.neg_mem _ hz
  simp

theorem stock_anti (hf : Ranks.Filtered F) (hle : q ≤ q') :
    Stock F tag a b i q' ≤ Stock F tag a b i q := by
  intro n z hz
  obtain ⟨h,v,hv,hv',hi,hr⟩ := mem_stock.mp hz
  exact mem_stock.mpr ⟨h,v,hv,hv',hi,fun h => hf.anti (by omega) (hr h)⟩

theorem stock_left (hf : Ranks.Filtered F) : Left F (Stock F tag a b i q) := by
  intro d n r z hr hz
  obtain ⟨h,v,hv,hv',hi,hs⟩ := mem_stock.mp hz
  refine mem_stock.mpr ⟨hf.mul hr h,fun c => r * v c,?_,?_,?_,?_⟩
  · intro c
    exact hf.anti (by omega) (hf.mul hr (hv c))
  · intro c hc ht
    exact hf.anti (by omega) (hf.mul hr (hv' c hc ht))
  · rw [← mul_sub,add_assoc d]
    exact hf.mul hr hi
  intro j
  simp only [mul_assoc,← Finset.mul_sum]
  exact hf.anti (by omega) (hf.mul hr (hs j))

end
end UnitDistance.Ihara.Three
