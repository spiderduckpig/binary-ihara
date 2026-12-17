module

public import UnitDistance.BinaryTower.SolutionUnit

@[expose] public section

/-! Lifting generation from the first degree to the entire filtered
algebra. The ambient algebra need not be finite dimensional. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates
open Weights Finset
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

variable {R : Type*} [Ring R] {M A : Type*} [Field M]
    [Ring A] [Algebra M A] (ι : R →+* A) (S : Subalgebra M A)
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {L N : ℕ}

def word (x : ℕ → R) (l : List (Fin N)) : R :=
  (l.map (fun i => x i.val)).prod

def Graded (W : ℕ → AddSubgroup R) (x : ℕ → R) (N : ℕ) :=
  ∀ n, W n ≤ AddSubgroup.closure {z | ∃ l : List (Fin N), l.length = n ∧ word x l = z}
    ⊔ W (n+1)

theorem word_mem (g : Weights W x) (l : List (Fin N)) : word x l ∈ W l.length := by
  induction l with
  | nil => exact g.unit
  | cons i l ih =>
    rw [List.length_cons,Nat.add_comm]
    exact g.mul (g.letters _) ih

theorem word_lift (g : Weights W x)
    (h : ∀ i : Fin N, ι (x i.val) ∈ S.toSubmodule ⊔ extSpace M ι (W 2)) (l : List (Fin N)) :
    ι (word x l) ∈ S.toSubmodule ⊔ extSpace M ι (W (l.length+1)) := by
  induction l with
  | nil =>
    rw [word,List.map_nil,List.prod_nil,map_one]
    exact Submodule.mem_sup_left S.one_mem
  | cons i l ih =>
    obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp (h i)
    obtain ⟨c,hc,d,hd,hcd⟩ := Submodule.mem_sup.mp ih
    have hx : a ∈ extSpace M ι (W 1) := by
      have he : extSpace M ι (W 2) ≤ extSpace M ι (W 1) :=
        Submodule.span_mono (Set.image_mono (g.anti (by decide)))
      have hu := Submodule.sub_mem _ (base_mem ι M (g.letters i.val)) (he hb)
      rwa [← hab,add_sub_cancel_right] at hu
    have h₁ := ext_mul ι g hx hd
    have h₂ := ext_mul ι g hb (base_mem ι M (word_mem g l))
    rw [show 1 + (l.length+1) = l.length+1+1 by omega] at h₁
    rw [show 2 + l.length = l.length+1+1 by omega] at h₂
    rw [List.length_cons,show word x (i::l) = x i.val * word x l from rfl,map_mul]
    refine Submodule.mem_sup.mpr ⟨a*c,S.mul_mem ha hc,_,Submodule.add_mem _ h₁ h₂,?_⟩
    rw [← add_assoc,← mul_add,hcd,← add_mul,hab]

theorem generate (g : Weights W x) (h₀ : W 0 = ⊤) (hl : W (L+1) = ⊥)
    (hg : Graded W x N)
    (h : ∀ i : Fin N, ι (x i.val) ∈ S.toSubmodule ⊔ extSpace M ι (W 2)) :
    ∀ r, ι r ∈ S := by
  have he : ∀ n ≤ L+1, W n ≤ S.toSubring.toAddSubgroup.comap ι.toAddMonoidHom := by
    intro n hn
    induction hn using Nat.decreasingInduction with
    | self => rw [hl]; exact bot_le
    | of_succ n hn ih =>
      apply (hg n).trans
      refine sup_le ?_ ih
      rw [AddSubgroup.closure_le]
      rintro _ ⟨l,rfl,rfl⟩
      have hh := word_lift ι S g h l
      have hu : extSpace M ι (W (l.length+1)) ≤ S.toSubmodule := by
        apply Submodule.span_le.mpr
        rintro _ ⟨r,hr,rfl⟩
        exact ih hr
      exact (sup_le le_rfl hu) hh
  exact fun r => he 0 (Nat.zero_le _) (show r ∈ W 0 by rw [h₀]; trivial)

end
end UnitDistance.BinaryTower.Slope.Coordinates
