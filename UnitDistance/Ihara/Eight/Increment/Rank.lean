module

public import UnitDistance.Ihara.Eight.Delay

@[expose] public section

/-!
# The rank added by one row in an arbitrary coordinate space

Only the old row space and the coefficient algebra have to be finite
dimensional. Work with their images in the quotient at each cutoff.
-/

namespace UnitDistance.Ihara.Eight.Increment
open Three Ranks Finset Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K B ι : Type} [Field K] [Ring B] [Algebra K B]

private theorem added {V : Type} [AddCommGroup V] [Module K V]
    [FiniteDimensional K B] (S : Submodule K V) [FiniteDimensional K S]
    (f : B →ₗ[K] V) :
    dim (S ⊔ LinearMap.range f) - dim S =
      (finrank K B : ℚ) - dim (S.comap f) := by
  have h₁ := dim_map f (S.comap f)
  rw [Submodule.map_comap_eq, inf_eq_right.mpr (LinearMap.ker_le_comap f), inf_comm] at h₁
  have h₂ := dim_map f ⊤
  rw [Submodule.map_top, top_inf_eq, dim_top] at h₂
  have h₃ : dim (S ⊔ LinearMap.range f) + dim (S ⊓ LinearMap.range f) =
      dim S + dim (LinearMap.range f) := by
    simp only [dim, ← Nat.cast_add, Submodule.finrank_sup_add_finrank_inf_eq]
  linarith only [h₁,h₂,h₃]

def kernel (F : Flag K B) (R : Submodule K (ι → B)) (b : ι → B) (n : ℕ) :
    Submodule K B := (R ⊔ Ranks.W F n).comap (multiply K b)

def gain (F : Flag K B) (R : Submodule K (ι → B)) (b : ι → B) (n : ℕ) : ℚ :=
  seen F (R ⊔ row K b) n - seen F R n

theorem gain_eq [FiniteDimensional K B] (F : Flag K B) (R : Submodule K (ι → B))
    [FiniteDimensional K R] (b : ι → B) (n : ℕ) :
    gain F R b n = (finrank K B : ℚ) - dim (kernel F R b n) := by
  let p := (Ranks.W F n (ι:=ι)).mkQ
  change dim ((R ⊔ LinearMap.range (multiply K b)).map p) - dim (R.map p) = _
  rw [Submodule.map_sup, ← LinearMap.range_comp, added, Submodule.comap_comp,
    Submodule.comap_map_eq]
  unfold p
  rw [Submodule.ker_mkQ]
  rfl

/-- At coefficient depth s, the hidden classes are the initial forms of
elements of the kernel. -/
def hidden (F : Flag K B) (J : Submodule K B) (s : ℕ) :=
  F (s+1) ⊔ (F s ⊓ J)

def step (F : Flag K B) (J : Submodule K B) (s : ℕ) : ℚ :=
  dim (F s) - dim (hidden F J s)

variable {F : Flag K B} {R : Submodule K (ι → B)} {b : ι → B} {L d : ℕ}

theorem step_eq [FiniteDimensional K B] (hf : Filtered F) (J : Submodule K B) (s : ℕ) :
    step F J s = (dim (F s) - dim (F s ⊓ J)) -
      (dim (F (s+1)) - dim (F (s+1) ⊓ J)) := by
  have h := dim_sup (F (s+1)) (F s ⊓ J)
  rw [← inf_assoc, inf_eq_left.mpr (hf.anti (Nat.le_succ s))] at h
  unfold step hidden
  linarith only [h]

theorem gain_sum [FiniteDimensional K B] [FiniteDimensional K R]
    (hf : Filtered F) (hm : F L = ⊥) (b : ι → B) (n : ℕ) :
    gain F R b n = ∑ s ∈ range L, step F (kernel F R b n) s := by
  let J := kernel F R b n
  let f := fun s => dim (F s) - dim (F s ⊓ J)
  rw [gain_eq]
  calc
    _ = f 0 - f L := by simp only [f,J,hf.whole,dim_top,top_inf_eq,hm,bot_inf_eq,sub_self,sub_zero]
    _ = ∑ s ∈ range L, (f s - f (s+1)) := (sum_range_sub' f L).symm
    _ = _ := sum_congr rfl fun s _ => (step_eq hf J s).symm

theorem delay_eq (hf : Filtered F) (d q s : ℕ) :
    Delay F R b d q s = hidden F (kernel F R b (d+s+q-1)) s := by
  ext z
  constructor
  · rintro ⟨hz,u,hu,hu'⟩
    have h : u ∈ F s := by
      simpa only [sub_add_cancel] using (F s).add_mem (hf.anti (Nat.le_succ _) hu) hz
    refine Submodule.mem_sup.mpr ⟨z-u,?_,u,⟨h,hu'⟩,sub_add_cancel _ _⟩
    simpa only [neg_sub] using (F (s+1)).neg_mem hu
  · intro hz
    obtain ⟨w,hw,u,⟨hu,hu'⟩,rfl⟩ := Submodule.mem_sup.mp hz
    refine ⟨(F s).add_mem (hf.anti (Nat.le_succ _) hw) hu,u,?_,hu'⟩
    rw [add_comm w u,sub_add_cancel_left]
    exact (F (s+1)).neg_mem hw

theorem early (hf : Filtered F) (hr : RowStable R)
    (hb : b ∈ R ⊔ Ranks.W F (d-1)) {s n : ℕ} (hn : n < d+s) :
    step F (kernel F R b n) s = 0 := by
  have h : F s ≤ kernel F R b n := by
    intro u hu
    exact mono hf (j:=s+(d-1)) (by omega) (act hf hr hu hb)
  rw [step,hidden,inf_eq_left.mpr h,sup_eq_right.mpr (hf.anti (Nat.le_succ s)),sub_self]

end
end UnitDistance.Ihara.Eight.Increment
