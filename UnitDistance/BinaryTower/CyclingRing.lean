module

public import UnitDistance.BinaryTower.CyclingOrbit
public import UnitDistance.BinaryTower.PeriodicData

@[expose] public section

/-! Finite crossed quotients for all positive residue degrees. Use every translate in the defining ideal. -/
namespace UnitDistance.BinaryTower.Presentation
open Module Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Slope (Weights Anchors atScale)
open Slope.Weights (shiftLetters)

namespace Cycling
variable {R S : Type} [Ring R] [Ring S] {L H r : ℕ} (d : ℕ) {C : Cut}

def equation (x : Fin (d+2) → R) (H L s j m : ℕ) :=
  atScale (shiftLetters (orbit H x) s) L j m

theorem map_eq (f : R →+* S) (x : Fin (d+2) → R) (s j m : ℕ) :
    f (equation d x H L s j m) = equation d (f ∘ x) H L s j m := by
  rw [equation,scale_map,mapped]; rfl

def constraints (C : Cut) (L H : ℕ) : Set (Free (Fin (d+2))) :=
  {z | z ∈ level X (L+1) ∨
    ∃ s j m, label C L j m ∧ z = equation d X H L s j m}

abbrev D (C : Cut) (L H : ℕ) := AlgebraOf (constraints d C L H)
abbrev letters (C : Cut) (L H : ℕ) := gen (constraints d C L H)
abbrev F (C : Cut) (L H : ℕ) := level (letters d C L H)

theorem all_quad (C : Cut) (H : ℕ) (hl : 0 < L) :
    constraints d C L H ⊆ ↑(level (X : Fin (d+2) → Free (Fin (d+2))) 2) := by
  rintro z (h|⟨s,j,m,h,rfl⟩)
  · exact down X (by omega : 2 ≤ L+1) h
  exact down X (at_least_two h) (scale_depth (orb_weight X H) s h)

theorem char (C : Cut) (H : ℕ) (hl : 0 < L) : CharP (D d C L H) 2 :=
  Presentation.char _ (fun _ h => down X (by decide : 1 ≤ 2) (all_quad d C H hl h))

instance df (C : Cut) (L H : ℕ) : Finite (D d C L H) :=
  finite_quotient _ (n:=L+1) (fun _ h => .inl h)

theorem terminal (C : Cut) (L H : ℕ) : F d C L H (L+1) = ⊥ :=
  truncated _ (n:=L+1) (fun _ h => .inl h)

theorem unit_pow (C : Cut) (hl : 0 < L) (hr : L < 2^r) :
    clock (letters d C L (2^r)) ^ (2^r) = 1 := by
  let := char d C (2^r) hl
  exact killed _ (terminal _ _ _ _) hr

theorem equations (C : Cut) (L H : ℕ) :
    Anchors C (orbit H (letters d C L H)) L := by
  rw [law]
  intro s j m h
  let q := project (constraints d C L H)
  have hz : q (equation d X H L s j m) = 0 := vanishes _ (.inr ⟨s,j,m,h,rfl⟩)
  exact (map_eq d q.toRingHom X s j m).symm.trans hz

theorem generates [Algebra k R] (x : Fin (d+2) → R) (hg : level x 0 = ⊤)
    (A : Subring R) (ha : ∀ i, orbit H x i ∈ A) (hu : clock x ∈ A) : A = ⊤ := by
  have he (i : Fin (d+2)) : x i ∈ A := by
    by_cases hi : i.val < (d+1)
    · have hh := ha i.val
      rw [initial x i.val hi] at hh
      exact hh
    rw [show i = Fin.last (d+1) by apply Fin.ext; change i.val = (d+1); omega]
    have hz := A.sub_mem hu A.one_mem
    rwa [clock,add_sub_cancel_left] at hz
  apply top_unique
  intro z htop
  clear htop
  have hz : z ∈ level x 0 := by rw [hg]; trivial
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨u,_,rfl⟩ := hz
    change (List.map x u).prod ∈ A
    exact A.list_prod_mem (fun _ h => by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact he i)
  | zero => exact A.zero_mem
  | add z w _ _ hz hw => exact A.add_mem hz hw
  | smul c z _ hz =>
    rcases (by decide : ∀ c : k, c = 0 ∨ c = 1) c with rfl|rfl
    · rw [zero_smul]; exact A.zero_mem
    · rwa [one_smul]

end Cycling

end
end UnitDistance.BinaryTower.Presentation
