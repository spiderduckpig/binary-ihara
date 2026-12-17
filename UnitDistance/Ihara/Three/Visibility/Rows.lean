module

public import UnitDistance.Ihara.Three.Stock
public import UnitDistance.Ihara.Ranks.Average
public import UnitDistance.Ihara.Three.Visibility.Order

@[expose] public section

/-!
# Removing hidden leading coefficients

Use one block for every row and coefficient degree. Higher shifted
degrees come first. At equal degree only a strictly smaller tag counts
as earlier, so different rows with the same tag stay incomparable.
-/

namespace UnitDistance.Ihara.Three.Visibility
open Ranks Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {k B ι I : Type} [Field k] [Ring B] [Algebra k B]
    {F : Flag k B} {m : ℕ} (tag a : I → ℕ) (b : I → ι → B)

def before (e c : I × Fin m) : Prop :=
  a c.1 + c.2.val < a e.1 + e.2.val ∨
    a c.1 + c.2.val = a e.1 + e.2.val ∧ tag e.1 < tag c.1

theorem order [Fintype I] (m : ℕ) :
    WellFounded (fun c e : I × Fin m => before tag a e c) := by
  let _ : IsStrictOrder (I × Fin m) (fun c e => before tag a e c) := {
    irrefl := by intro c; simp [before]
    trans := by intro c e w h h'; unfold before at *; omega }
  exact Set.wellFoundedOn_univ.mp Set.finite_univ.wellFoundedOn

def layer (F : Flag k B) (b : I → ι → B) (c : I × Fin m) : Submodule k (ι → B) :=
  (F c.2.val).map (multiply k (b c.1))

def lower (F : Flag k B) (tag a : I → ℕ) (b : I → ι → B) (n : ℕ) (c : I × Fin m) :=
  Ranks.W F n ⊔ prior (before tag a) (layer F b) c

theorem spans (hf : Filtered F) (hm : F m = ⊥) :
    (⨆ i, row k (b i)) ≤ ⨆ c : I × Fin m, layer F b c := by
  apply iSup_le
  intro i
  rintro _ ⟨z,rfl⟩
  have hz : z ∈ F 0 := by rw [hf.whole]; trivial
  by_cases h : 0 < m
  · exact (le_iSup (layer F b) (i,⟨0,h⟩)) (show _ ∈ layer F b (i,⟨0,h⟩) from ⟨z,hz,rfl⟩)
  · rw [hf.end_le hm (by omega), Submodule.mem_bot] at hz
    simp [hz]

theorem mem_lower (hf : Filtered F) (hm : F m = ⊥) (n : ℕ) (c : I × Fin m)
    (i : I) {s : ℕ} {z : B} (hz : z ∈ F s)
    (h : a c.1 + c.2.val < a i + s ∨
      a c.1 + c.2.val = a i + s ∧ tag i < tag c.1) :
    multiply k (b i) z ∈ lower F tag a b n c := by
  by_cases hs : s < m
  · let e : I × Fin m := (i,⟨s,hs⟩)
    have he : layer F b e ≤ prior (before tag a) (layer F b) c :=
      le_iSup₂_of_le e (show before tag a e c from h) le_rfl
    exact Submodule.mem_sup_right (he (show _ ∈ layer F b e from ⟨z,hz,rfl⟩))
  · rw [hf.end_le hm (by omega), Submodule.mem_bot] at hz
    simp [hz]

variable [Fintype I]

theorem hidden (hf : Filtered F) (hm : F m = ⊥) (n : ℕ) (c : I × Fin m)
    {q : ℕ}
    (hn : n ≤ a c.1 + c.2.val + q - 1) :
    Stock F tag a b c.1 q c.2.val ≤
      F c.2.val ⊓ (lower F tag a b n c).comap (multiply k (b c.1)) := by
  intro z hz
  obtain ⟨hz',v,hv,hv',he,hb⟩ := mem_stock.mp hz
  let R := lower F tag a b n c
  let f := fun i => multiply k (b i) (v i)
  have hsum : (∑ i, f i) ∈ R := by
    apply Submodule.mem_sup_left
    apply Ranks.mem_W.mpr
    intro j
    rw [Finset.sum_apply]
    exact hf.anti hn (hb j)
  have hrest : (∑ i ∈ univ.erase c.1, f i) ∈ R := by
    refine Submodule.sum_mem _ fun i hi => ?_
    by_cases hi' : tag c.1 ≤ tag i
    · exact mem_lower tag a b hf hm n c i (hv' i (mem_erase.mp hi).1 hi') (by omega)
    · exact mem_lower tag a b hf hm n c i (hv i) (by omega)
  have htop : f c.1 ∈ R := by
    rw [← add_sum_erase _ f (mem_univ c.1)] at hsum
    simpa only [add_sub_cancel_right] using R.sub_mem hsum hrest
  have hd : f c.1 - multiply k (b c.1) z ∈ R := by
    change multiply k (b c.1) (v c.1) - _ ∈ R
    rw [← map_sub]
    exact mem_lower tag a b hf hm n c c.1 he (by omega)
  refine ⟨hz', ?_⟩
  change multiply k (b c.1) z ∈ R
  simpa only [sub_sub_cancel] using R.sub_mem htop hd

end
end UnitDistance.Ihara.Three.Visibility
