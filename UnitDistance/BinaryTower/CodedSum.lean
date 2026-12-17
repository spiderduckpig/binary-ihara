module

public import UnitDistance.BinaryTower.Realizes

@[expose] public section

/-! The pruned list of weight splits has the same sum modulo the next
filtration step as the full convolution. -/
namespace UnitDistance.BinaryTower.Trace.Raw.Code
open Slope Finset
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

variable {R : Type*} [Ring R] {x : ℕ → R} {W : ℕ → AddSubgroup R}
    {b n f : ℕ}

def elem (x : ℕ → R) (f b i : ℕ) :=
  if i=b then 0 else qc x f i * pc x (b-i)

def shortList (b n : ℕ) :=
  (range (b+1)).filter fun i => ones i + ones (b-i) ≤ n

theorem sum_splits (x : ℕ → R) (f b n : ℕ) :
    ((splits b n).map (fun p => elem x f b p.1)).sum =
    ∑ i ∈ shortList b n, elem x f b i := by
  rw [← List.sum_toFinset _ (splits_spec b n).1]
  refine sum_bij (fun p _ => p.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    obtain ⟨hl,he,ht,hk⟩ := ((splits_spec b n).2 p).mp (List.mem_toFinset.mp hp)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
  · intro p hp q hq he
    obtain ⟨_,h₁,h₂,_⟩ := ((splits_spec b n).2 p).mp (List.mem_toFinset.mp hp)
    obtain ⟨_,h₃,h₄,_⟩ := ((splits_spec b n).2 q).mp (List.mem_toFinset.mp hq)
    exact Prod.ext he (Prod.ext (by rw [h₁,h₃,he]) (by rw [h₂,h₄,he]))
  · intro i hi
    obtain ⟨hl,hk⟩ := mem_filter.mp hi
    exact ⟨(i,ones i,ones (b-i)),List.mem_toFinset.mpr (((splits_spec b n).2 _).mpr
      ⟨Nat.le_of_lt_succ (mem_range.mp hl),rfl,rfl,hk⟩),rfl⟩

theorem sum_full (x : ℕ → R) (f b : ℕ) :
    ∑ i ∈ range (b+1), elem x f b i = resto x f b := by
  rw [sum_range_succ,show elem x f b b=0 by simp [elem],add_zero]
  exact sum_congr rfl (fun i hi => ite_eq_right (mem_range.mp hi).ne)

theorem ignore (g : Weights W x) (f b n : ℕ) :
    ((splits b n).map (fun p => elem x f b p.1)).sum - resto x f b ∈ W (n+1) := by
  let π := QuotientAddGroup.mk' (W (n+1))
  rw [sum_splits,← sum_full]
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change π (_ - _) = 0
  rw [map_sub,sub_eq_zero,map_sum,map_sum]
  apply sum_subset (filter_subset _ _)
  intro i hi ht
  have hh : ¬ ones i + ones (b-i) ≤ n := fun he => ht (mem_filter.mpr ⟨hi,he⟩)
  rw [elem]
  split
  · exact map_zero _
  exact (QuotientAddGroup.eq_zero_iff _).mpr
    (g.anti (by omega : n+1 ≤ ones i + ones (b-i)) (g.mul ((g.both i).2 f) (g.both _).1))

theorem convolution (g : Weights W x) (P : Oracle) (f b n : ℕ) (hf : 0 < f)
    (hq : ∀ i j, i < b → Realizes W x j (P f i j) (qc x f i))
    (hp : ∀ i j, i < b → Realizes W x j (P 0 i j) (pc x i)) :
    Realizes W x n ((splits b n).flatMap (contribution P f b n)) (resto x f b) := by
  refine Realizes.weaken (Realizes.combine ?_) (ignore g f b n)
  intro p h
  obtain ⟨hl,he,ht,hk⟩ := ((splits_spec b n).2 p).mp h
  rw [contribution,elem]
  by_cases ha : p.1=b
  · rw [ite_eq_left (.inr ha),ite_eq_left ha]
    exact Realizes.nil
  rw [ite_eq_right ha]
  by_cases hb : p.1<f
  · rw [ite_eq_left (.inl hb),qc_lt x hb,zero_mul]
    exact Realizes.nil
  rw [ite_eq_right (not_or.mpr ⟨hb,ha⟩),he,ht]
  exact Realizes.product g (i:=ones p.1) (j:=ones (b-p.1)) (by omega)
    (hq _ _ (by omega)) (hp _ _ (by omega)) ((g.both _).2 _) (g.both _).1

end
end UnitDistance.BinaryTower.Trace.Raw.Code
