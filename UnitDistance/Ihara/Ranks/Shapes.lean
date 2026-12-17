module

public import UnitDistance.Ihara.Ranks.Derivative
public import Mathlib.Tactic.Abel

@[expose] public section

/-! Leading terms of the square and bracket equations suffice for the
first price, with no independence assumption on their global letters. -/

namespace UnitDistance.Ihara.Ranks
open Module
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open UnitDistance.BinaryTower.Presentation
variable {B ι : Type} [Ring B] [Algebra (ZMod 2) B]


variable {K : Type*} [Field K] [Algebra K B]
  {F : ℕ → Submodule K B} {x : ι → B} {a p y q : Free ι} {l : ℕ}

theorem Filtered.any (h : Filtered F) (u : B) : u ∈ F 0 := by rw [h.whole]; trivial

theorem Filtered.level_le (h : Filtered F) (hx : ∀ i, x i ∈ F 1) {n : ℕ}
    {u : B} (hu : u ∈ level x n) : u ∈ F n := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w,hw,rfl⟩ := hv
    apply h.anti (show n ≤ w.length from hw)
    clear hw
    induction w with
    | nil => exact h.any _
    | cons i w ih =>
      rw [cons,List.length_cons,Nat.add_comm]
      exact h.mul (hx i) ih
  | zero => exact Submodule.zero_mem _
  | add u v _ _ hu hv => exact Submodule.add_mem _ hu hv
  | smul c u _ hu =>
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl|rfl
    · rw [zero_smul]; exact Submodule.zero_mem _
    · rwa [one_smul]

theorem Filtered.eval_mem (h : Filtered F) (hx : ∀ i, x i ∈ F 1)
    {n : ℕ} (ha : a ∈ level X n) : eval x a ∈ F n :=
  h.level_le hx (eval_level x ha)

theorem Filtered.D_mem (h : Filtered F) (hx : ∀ i, x i ∈ F 1)
    {n : ℕ} (ha : a ∈ level X (n+1)) (j : ι) : D x a j ∈ F n :=
  h.level_le hx (D_drops x ha j)

theorem square_term (h : Filtered F) (hx : ∀ i, x i ∈ F 1)
    (ha : a ∈ level X 1) (hp : p - a * a ∈ level X 3) (j : ι) :
    D x p j - eval x a * D x a j ∈ F 2 := by
  have hh := h.D_mem hx (n:=2) hp j
  rw [map_sub,Pi.sub_apply,D_product _ _ ha] at hh
  exact hh

theorem square_of_form (h : Filtered F) (hx : ∀ i, x i ∈ F 1)
    (ha : a ∈ level X 1) (hp : p - a * a ∈ level X 3) (h0 : eval x p = 0) :
    Square F (eval x a) (D x p) := by
  refine ⟨h.eval_mem hx ha,?_,D x a,square_term h hx ha hp⟩
  have hh := h.eval_mem hx hp
  rw [map_sub,map_mul,h0,zero_sub] at hh
  exact (Submodule.neg_mem_iff _).mp hh

theorem outer_data (h : Filtered F) (hx : ∀ i, x i ∈ F 1)
    (ha : a ∈ level X 1) (hp : p - a * a ∈ level X 3) (h0 : eval x p = 0)
    (hl : 2 ≤ l) (hy : y ∈ level X (l-1))
    (hq : q - (a*y - y*a) ∈ level X (l+1)) (hq0 : eval x q = 0) :
    (∀ j, D x q j ∈ F (l-1)) ∧ eval x y ∈ F (l-1) ∧
      ∀ j, eval x a * D x q j + eval x y * D x p j ∈ F (l+1) := by
  have hy1 : y ∈ level X 1 := down X (by omega : 1 ≤ l-1) hy
  have hz : eval x a * eval x y - eval x y * eval x a ∈ F (l+1) := by
    have hh := h.eval_mem hx hq
    rw [map_sub,map_sub,map_mul,map_mul,hq0,zero_sub] at hh
    exact (Submodule.neg_mem_iff _).mp hh
  refine ⟨?_,h.eval_mem hx hy,?_⟩
  · intro j
    have hq' : q ∈ level X l := by
      have h₁ := mul ha hy
      have h₂ := mul hy ha
      rw [show 1+(l-1)=l by omega] at h₁
      rw [show l-1+1=l by omega] at h₂
      simpa only [sub_add_cancel] using
        (Submodule.add_mem (level X l) (down X (Nat.le_succ _) hq) (Submodule.sub_mem _ h₁ h₂))
    exact h.D_mem hx (n:=l-1) (by rwa [show l-1+1=l by omega]) j
  · intro j
    have ht := h.D_mem hx hq j
    rw [map_sub,map_sub,Pi.sub_apply,Pi.sub_apply,D_product _ _ hy1,D_product _ _ ha] at ht
    have H₁ := h.mul (h.eval_mem hx ha) ht
    have H₂ := h.mul (h.eval_mem hx hy) (square_term h hx ha hp j)
    have H₃ := h.mul (square_of_form h hx ha hp h0).square
      (h.D_mem hx (n:=l-2) (a:=y) (by rwa [show l-2+1=l-1 by omega]) j)
    have H₄ := h.mul hz (h.any (D x a j))
    rw [show 1+l=l+1 by omega] at H₁
    rw [show l-1+2=l+1 by omega] at H₂
    rw [show 3+(l-2)=l+1 by omega] at H₃
    rw [Nat.add_zero] at H₄
    have hz' := Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ H₁ H₂) H₃) H₄
    convert hz' using 1
    simp only [mul_add,sub_mul,mul_sub,mul_assoc]
    abel

theorem outer_of_form (h : Filtered F) (hx : ∀ i, x i ∈ F 1)
    (ha : a ∈ level X 1) (hp : p - a * a ∈ level X 3) (h0 : eval x p = 0)
    (hl : 2 ≤ l) (hy : y ∈ level X (l-1))
    (hq : q - (a*y - y*a) ∈ level X (l+1)) (hq0 : eval x q = 0) :
    Outer F (eval x a) (D x p) (D x q) l := by
  obtain ⟨hd,_,hc⟩ := outer_data h hx ha hp h0 hl hy hq hq0
  exact ⟨by omega,hd,eval x y,hc⟩

end
end UnitDistance.Ihara.Ranks
