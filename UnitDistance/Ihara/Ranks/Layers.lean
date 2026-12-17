module

public import UnitDistance.Ihara.Ranks.Dimensions

@[expose] public section

/-! Right multiplication by a letter between successive layers.
A square that vanishes to order three gives a complex. Its successive
ranks count both the square row and the saved outer-letter multiples. -/

namespace UnitDistance.Ihara.Ranks
open Module Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {k B ι : Type*} [Field k] [Ring B] [Algebra k B]

variable {F : ℕ → Submodule k B} {x : B} {r s : ι → B}

/-- Rank of right multiplication by x on layer n, with the zero at
index zero so that shifts are exact on natural indices. -/
def step (F : ℕ → Submodule k B) (x : B) : ℕ → ℚ
  | 0 => 0
  | n+1 => dim (F (n+2) ⊔ (F n).map (LinearMap.mulRight k x)) - dim (F (n+2))

variable [FiniteDimensional k B]

theorem step_succ (F : ℕ → Submodule k B) (x : B) (n : ℕ) :
    step F x (n+1) =
      dim (F n) - dim (F n ⊓ (F (n+2)).comap (LinearMap.mulRight k x)) :=
  new_dim _ _ _

theorem chain (hf : Filtered F) (hx : x ∈ F 1) (hs : x*x ∈ F 3) (n : ℕ) :
    step F x n + step F x (n+1) ≤ size F (n+1) - size F n := by
  have ha (m) : F (m+1) ≤ F m ⊓ (F (m+2)).comap (LinearMap.mulRight k x) :=
    fun _ hy => ⟨hf.anti (Nat.le_succ _) hy,hf.mul (i:=m+1) (j:=1) hy hx⟩
  rw [step_succ,size_eq,size_eq]
  cases n with
  | zero => rw [step]; linarith only [dim_mono (ha 0)]
  | succ n =>
    have hb : (F n).map (LinearMap.mulRight k x) ≤
        F (n+1) ⊓ (F (n+1+2)).comap (LinearMap.mulRight k x) := by
      rintro _ ⟨v,hv,rfl⟩
      refine ⟨hf.mul hv hx,?_⟩
      change v*x*x ∈ F (n+3)
      rw [mul_assoc]
      exact hf.mul hv hs
    rw [step]
    linarith only [dim_mono (sup_le (ha (n+1)) hb)]

variable [Fintype ι]

omit [FiniteDimensional k B] [Fintype ι] in
theorem Square.order (hf : Filtered F) (hr : Square F x r) (j : ι) : r j ∈ F 1 := by
  obtain ⟨v,hv⟩ := hr.shape
  have h := hf.mul hr.degree (show v j ∈ F 0 by rw [hf.whole]; trivial)
  simpa only [sub_add_cancel] using
    (Submodule.add_mem (F 1) (hf.anti (by decide : 1 ≤ 2) (hv j)) h)

theorem square_rank (hf : Filtered F) (hr : Square F x r) (n : ℕ) :
    seen F (row k r) n ≤ size F (n-2) + step F x (n-1) := by
  rw [seen_row,size_eq]
  rcases n with _|_|n
  · rw [Nat.zero_sub,step]
    have h : F 0 ≤ (W F 0).comap (multiply k r) := by
      intro y _
      exact mem_W.mpr (fun _ => by rw [hf.whole]; trivial)
    linarith only [dim_mono h]
  · change _ ≤ (_ - dim (F 0)) + 0
    have h : F 0 ≤ (W F 1).comap (multiply k r) := by
      intro y hy
      exact mem_W.mpr (fun j => hf.mul hy (hr.order hf j))
    linarith only [dim_mono h]
  · rw [show n+2-2=n by omega,show n+2-1=n+1 by omega,step_succ]
    have h : F n ⊓ (F (n+2)).comap (LinearMap.mulRight k x) ≤
        (W F (n+2)).comap (multiply k r) := by
      intro y hy
      apply mem_W.mpr
      intro j
      obtain ⟨v,hv⟩ := hr.shape
      have h₁ := hf.mul hy.1 (hv j)
      have h₂ := hf.mul (show y*x ∈ F (n+2) from hy.2)
          (show v j ∈ F 0 by rw [hf.whole]; trivial)
      rw [Nat.add_zero,mul_assoc] at h₂
      rw [mul_sub] at h₁
      change y*r j ∈ F (n+2)
      simpa only [sub_add_cancel] using Submodule.add_mem _ h₁ h₂
    linarith only [dim_mono h]

theorem outer_rank (hf : Filtered F) {l : ℕ} (hs : Outer F x r s l) (n : ℕ) :
    seen F (row k r ⊔ row k s) n - seen F (row k r) n ≤
    size F (n-(l-1)) - step F x (n-l) := by
  rw [added_row,size_eq]
  have h : F (n-(l-1)) ≤ (W F n ⊔ row k r).comap (multiply k s) := by
    intro y hy
    apply (le_sup_left : W F n ≤ W F n ⊔ row k r)
    exact mem_W.mpr fun j => hf.anti (by omega : n ≤ n-(l-1)+(l-1)) (hf.mul hy (hs.degree j))
  by_cases hn : n ≤ l
  · rw [Nat.sub_eq_zero_of_le hn,step,sub_zero]
    exact sub_le_sub_left (dim_mono h) _
  set d := n - l - 1
  have hl := hs.positive
  have h' : (F d).map (LinearMap.mulRight k x) ≤
      (W F n ⊔ row k r).comap (multiply k s) := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨y,hy⟩ := hs.cancel
    let z := multiply k s (v*x)
    let u := multiply k r (v*y)
    have hw : z+u ∈ W F n := by
      apply mem_W.mpr
      intro j
      change v*x*s j + v*y*r j ∈ F n
      rw [mul_assoc,mul_assoc,← mul_add]
      exact hf.anti (by omega : n ≤ d+(l+1)) (hf.mul hv (hy j))
    have hu : u ∈ row k r := ⟨v*y,rfl⟩
    exact Submodule.mem_sup.mpr ⟨z+u,hw,-u,Submodule.neg_mem _ hu,add_neg_cancel_right z u⟩
  rw [show n-l=d+1 by omega,step,show d+2=n-(l-1) by omega]
  linarith only [dim_mono (sup_le h h')]

end
end UnitDistance.Ihara.Ranks
