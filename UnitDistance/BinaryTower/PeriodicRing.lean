module

public import UnitDistance.BinaryTower.LinearLetters
public import UnitDistance.BinaryTower.RelationLabels

@[expose] public section

/-! A universal finite algebra on periodic letters subject to all square
and sparse equations, truncated by word length. Its map to a crossed
presentation will be used for the local Galois representation. -/
namespace UnitDistance.BinaryTower.Presentation
open Module Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

open Slope Weights
namespace Periodic

variable {N L : ℕ} {C : Cut}

def ix (p : 0 < N) (i : ℕ) : Fin N := ⟨i%N,Nat.mod_lt _ p⟩
def letters (p : 0 < N) (i : ℕ) : Free (Fin N) := X (ix p i)

def rels (C : Cut) (L : ℕ) (p : 0 < N) : Set (Free (Fin N)) :=
  {z | z ∈ level X (L+1) ∨ ∃ i j m, label C L j m ∧
    z = atScale (shiftLetters (letters p) i) L j m}

abbrev RingOf (C : Cut) (L : ℕ) (p : 0 < N) := AlgebraOf (rels C L p)
def symbol (C : Cut) (L : ℕ) (p : 0 < N) : ℕ → RingOf C L p :=
  gen (rels C L p) ∘ ix p
def W (C : Cut) (L : ℕ) (p : 0 < N) (i : ℕ) : AddSubgroup (RingOf C L p) :=
  (level (gen (rels C L p)) i).toAddSubgroup

theorem ix_fin (p : 0 < N) (i : Fin N) : ix p i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem at_fin (C : Cut) (L : ℕ) (p : 0 < N) (i : Fin N) :
    symbol C L p i.val = gen (rels C L p) i := congrArg _ (ix_fin p i)

theorem period (C : Cut) (L : ℕ) (p : 0 < N) (i : ℕ) :
    symbol C L p (i+N) = symbol C L p i := by
  exact congrArg (gen (rels C L p)) (Fin.ext (Nat.add_mod_right i N))

theorem weight (C : Cut) (L : ℕ) (p : 0 < N) : Weights (W C L p) (symbol C L p) :=
  weights _ _

theorem stage_zero (C : Cut) (L : ℕ) (p : 0 < N) : W C L p 0 = ⊤ := by
  rw [W,whole]; rfl

theorem trunc (C : Cut) (L : ℕ) (p : 0 < N) : W C L p (L+1) = ⊥ := by
  rw [W,truncated (rels C L p) (n:=L+1) (fun _ h => .inl h)]; rfl

theorem finite (C : Cut) (L : ℕ) (p : 0 < N) : Finite (RingOf C L p) :=
  finite_quotient _ (n:=L+1) (fun _ h => .inl h)

theorem quad (C : Cut) (p : 0 < N) (hl : 0 < L) :
    rels C L p ⊆ ↑(level (X : Fin N → Free (Fin N)) 2) := by
  rintro z (hz|⟨i,j,m,h,rfl⟩)
  · exact down X (by omega : 2 ≤ L+1) hz
  have g := weights X (ix p)
  exact g.anti (at_least_two h) (scale_depth g i h)

theorem char (C : Cut) (p : 0 < N) (hl : 0 < L) : CharP (RingOf C L p) 2 :=
  Presentation.char _ (fun _ h => down X (by decide : 1 ≤ 2) (quad C p hl h))

theorem anchors (C : Cut) (L : ℕ) (p : 0 < N) : Anchors C (symbol C L p) L := by
  rw [law]
  intro i j m h
  let q := project (rels C L p)
  have hz : q (atScale (shiftLetters (letters p) i) L j m) = 0 :=
    vanishes _ (.inr ⟨i,j,m,h,rfl⟩)
  exact (scale_map q.toRingHom (letters p) i L j m).symm.trans hz

variable {R : Type} [Ring R] [Algebra k R]

theorem reaches {x : ℕ → R} (p : 0 < N) (hx : ∀ i, x (i+N) = x i)
    (h : Anchors C x L) (h₀ : level (fun i : Fin N => x i.val) (L+1) = ⊥) :
    ∃ φ : RingOf C L p →ₐ[k] R, ∀ i, φ (symbol C L p i) = x i := by
  let y := fun i : Fin N => x i.val
  have he (i : ℕ) : y (ix p i) = x i := by
    have ht := Fusion.repeat_period x hx (i%N) (i/N)
    rw [mul_comm (i/N),Nat.mod_add_div] at ht
    exact ht.symm
  have hl : ∀ r ∈ rels C L p, eval y r = 0 := by
    rintro r (hr|⟨i,j,m,hj,rfl⟩)
    · have ht : (level X (L+1)).map (eval y).toLinearMap = ⊥ := by
        rw [map_level,show eval y ∘ X = y by funext i; exact eval_X y i]
        exact h₀
      have hu : eval y r ∈ (level X (L+1)).map (eval y).toLinearMap := ⟨r,hr,rfl⟩
      rw [ht] at hu
      exact hu
    · have hu : (eval y).toRingHom ∘ letters p = x :=
        funext fun i => (eval_X y _).trans (he i)
      exact (scale_map (eval y).toRingHom (letters p) i L j m).trans
        (by rw [hu]; exact (law C L x).mp h i j m hj)
  obtain ⟨φ,hφ⟩ := lift (rels C L p) y hl
  exact ⟨φ,fun i => (hφ _).trans (he i)⟩

end Periodic

end
end UnitDistance.BinaryTower.Presentation
