module

public import UnitDistance.BinaryTower.OrbitRelations
public import UnitDistance.BinaryTower.PeriodicImage

@[expose] public section

/-! The actual seven-generator ring at precision L. A finite group with
the right universal ramification bound realizes at least these truncated
dimensions at every depth. -/
namespace UnitDistance.BinaryTower.Presentation
open Module Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Slope (Weights Anchors atScale)
open Slope.Weights (shiftLetters)

namespace Seven
variable {R S : Type} [Ring R] [Ring S] {L H r : ℕ} {C : Cut}

def constraints (C : Cut) (L H : ℕ) : Set (Free (Fin 7)) :=
  {z | z ∈ level X (L+1) ∨
    ∃ (s : Fin 6), ∃ j m, label C L j m ∧ z = equation X H L s j m}

abbrev D (C : Cut) (L H : ℕ) := AlgebraOf (constraints C L H)
abbrev letters (C : Cut) (L H : ℕ) := gen (constraints C L H)
abbrev F (C : Cut) (L H : ℕ) := level (letters C L H)

theorem all_quad (C : Cut) (H : ℕ) (hl : 0 < L) :
    constraints C L H ⊆ ↑(level (X : Fin 7 → Free (Fin 7)) 2) := by
  rintro z (h|⟨s,j,m,h,rfl⟩)
  · exact down X (by omega : 2 ≤ L+1) h
  exact down X (at_least_two h) (degree X s h)

theorem char (C : Cut) (H : ℕ) (hl : 0 < L) : CharP (D C L H) 2 :=
  Presentation.char _ (fun _ h => down X (by decide : 1 ≤ 2) (all_quad C H hl h))

instance df (C : Cut) (L H : ℕ) : Finite (D C L H) :=
  finite_quotient _ (n:=L+1) (fun _ h => .inl h)

theorem terminal (C : Cut) (L H : ℕ) : F C L H (L+1) = ⊥ :=
  truncated _ (n:=L+1) (fun _ h => .inl h)

theorem unit_pow (C : Cut) (hl : 0 < L) (hr : L < 2^r) :
    clock (letters C L (2^r)) ^ (2^r) = 1 := by
  let := char C (2^r) hl
  exact killed _ (terminal _ _ _) hr

theorem equations (C : Cut) (hl : 0 < L) (hr : L < 2^r) :
    Anchors C (orbit (2^r) (letters C L (2^r))) L := by
  apply all (by positivity) (unit_pow C hl hr)
  intro s j m h
  let q := project (constraints C L (2^r))
  have hz : q (equation X (2^r) L s j m) = 0 := vanishes _ (.inr ⟨s,j,m,h,rfl⟩)
  exact (map_eq q.toRingHom X s j m).symm.trans hz

theorem generates [Algebra k R] (x : Fin 7 → R) (hg : level x 0 = ⊤)
    (A : Subring R) (ha : ∀ i, orbit H x i ∈ A) (hu : clock x ∈ A) : A = ⊤ := by
  have he (i : Fin 7) : x i ∈ A := by
    by_cases hi : i.val < 6
    · have hh := ha i.val
      rw [six x i.val hi] at hh
      exact hh
    rw [show i = 6 by apply Fin.ext; change i.val = 6; omega]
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

def model (C : Cut) (hl : 0 < L) (hr : L < 2^r) :
    Model C L r (D C L (2^r)) where
  F := F C L (2^r)
  x := orbit (2^r) (letters C L (2^r))
  u := clock (letters C L (2^r))
  full := whole _
  nil := terminal _ _ _
  weighted := orb_weight _ _
  first := by rw [clock,add_sub_cancel_left]; exact letter _ _
  shifts := shifts (by positivity) (unit_pow C hl hr)
  clock := unit_pow C hl hr
  period := period (unit_pow C hl hr)
  anchors := equations C hl hr
  generates := generates _ (whole _)

theorem groups (C : Cut) (hl : 0 < L) (hr : L < 2^r) :
    ∃ P : Type, ∃ _gp : Group P, Finite P ∧ IsPGroup 2 P ∧
      Ramification.Compare.Uniform P ((C.a:ℝ)/C.b) ∧ ∀ n,
      finrank k (D C L (2^r) ⧸ F C L (2^r) n) ≤
        finrank k (GroupAugmentation.A k P) - finrank k (GroupAugmentation.power k P n) :=
  (model C hl hr).realized hl

end Seven

end
end UnitDistance.BinaryTower.Presentation
