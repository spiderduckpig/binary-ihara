module

public import UnitDistance.BinaryTower.PeriodicRing
public import UnitDistance.BinaryTower.Generation

@[expose] public section

/-! The periodic algebra has every degree-one coordinate, and admits
the shift endomorphisms required in the local realization. -/
namespace UnitDistance.BinaryTower.Presentation
open Module Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

open Slope Slope.Weights Slope.Coordinates

namespace Periodic
variable {N L : ℕ} {C : Cut} {R : Type} [Ring R] [Algebra Presentation.k R]

theorem gr (C : Cut) (L : ℕ) (p : 0 < N) : Graded (W C L p) (symbol C L p) N := by
  intro n
  have he (l : List (Fin N)) :
      Coordinates.word (symbol C L p) l = Presentation.word (gen (rels C L p)) l := by
    unfold Coordinates.word Presentation.word
    exact congrArg List.prod (List.map_congr_left fun i _ => at_fin C L p i)
  have hv : {z | ∃ l : List (Fin N), l.length = n ∧ Coordinates.word (symbol C L p) l = z} =
      Presentation.word (gen (rels C L p)) '' {l | l.length = n} := by
    ext z
    simp only [Set.mem_setOf_eq,Set.mem_image,he]
  rw [hv]
  exact graded _ _

theorem dual (C : Cut) (hl : 0 < L) (p : 0 < N) :
    ∃ f : ℕ → RingOf C L p →+ Presentation.k, Dual (W C L p) (symbol C L p) N f := by
  choose g hg hu he using distinct _ (quad C p hl)
  refine ⟨fun i => (g (ix p i)).toAddMonoidHom,?_⟩
  constructor
  · exact fun _ _ _ h => LinearMap.mem_ker.mp (hg _ h)
  · exact fun _ _ => hu _
  · intro i hi j
    change g (ix p i) (gen (rels C L p) (ix p j)) = _
    rw [he]
    simp only [ix,Fin.mk.injEq,Nat.mod_eq_of_lt hi]

theorem respect {I : Type} {D : ℕ → AddSubgroup R} (y : I → R)
    (g : Weights D (fun _ => (0:R))) (hy : ∀ i, y i ∈ D 1) (n : ℕ) :
    (level y n).toAddSubgroup ≤ D n := by
  intro z hz
  change z ∈ level y n at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨u,hu,rfl⟩ := hz
    apply g.anti (show n ≤ u.length from hu)
    clear hu
    induction u with
    | nil => exact g.unit
    | cons i l ih =>
      rw [Presentation.cons,List.length_cons,Nat.add_comm]
      exact g.mul (hy i) ih
  | zero => exact AddSubgroup.zero_mem _
  | add a b _ _ ha hb => exact AddSubgroup.add_mem _ ha hb
  | smul c z _ hz =>
    rcases (by decide : ∀ c : Presentation.k, c=0 ∨ c=1) c with rfl|rfl
    · rw [zero_smul]; exact AddSubgroup.zero_mem _
    · rwa [one_smul]

theorem lift_to {D : ℕ → AddSubgroup R} {x : ℕ → R}
    (p : 0 < N) (hx : ∀ i, x (i+N) = x i) (h : Anchors C x L)
    (g : Weights D x) (hl : D (L+1) = ⊥) :
    ∃ φ : RingOf C L p →ₐ[Presentation.k] R, ∀ i, φ (symbol C L p i) = x i := by
  apply reaches p hx h
  apply bot_unique
  intro z hz
  have ht := respect (D:=D) (fun i : Fin N => x i.val)
    ⟨g.unit,g.anti,g.mul,fun _ => AddSubgroup.zero_mem _⟩ (fun _ => g.letters _) (L+1) hz
  rw [hl,AddSubgroup.mem_bot] at ht
  exact ht

theorem rotation (C : Cut) (L : ℕ) (p : 0 < N) (j : ℕ) :
    ∃ τ : RingOf C L p →ₐ[Presentation.k] RingOf C L p,
      ∀ i, τ (symbol C L p i) = symbol C L p (i+j) := by
  let x := symbol C L p
  have hg : ∀ i, shiftLetters x j (i+N) = shiftLetters x j i := by
    intro i
    rw [shiftLetters,shiftLetters,Nat.add_right_comm]
    exact period C L p _
  have ha : Anchors C (shiftLetters x j) L := by
    rw [law]
    intro i a b hab
    have he : shiftLetters (shiftLetters x j) i = shiftLetters x (i+j) := by
      funext q; simp [shiftLetters,add_assoc]
    rw [he]
    exact (law C L x).mp (anchors C L p) _ _ _ hab
  exact lift_to p hg ha ((weight C L p).shifted j) (trunc C L p)

end Periodic

end
end UnitDistance.BinaryTower.Presentation
