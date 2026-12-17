module

public import UnitDistance.BinaryTower.Matrices
public import UnitDistance.BinaryTower.LinearLetters

@[expose] public section

/-! Binary forms on the coefficient field recover the original filtration
from its span over the splitting field. This works over infinite fields. -/
namespace UnitDistance.BinaryTower.Presentation
open Module Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

open Slope.Coordinates (extSpace)
open Slope.Coordinates.Cross (extend)

variable {J : Type} [Fintype J] [DecidableEq J]
    {E : Type} [Field E] [CharP E 2]

def takeEntries (f : E →+ k) : Matrix J J E →+ Matrix J J k where
  toFun A := A.map f
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

theorem recover (f : E →+ k) (c : E) (A : Matrix J J k) :
    takeEntries f (c • extend E A) = f c • A := by
  ext i j
  change f (c * (ZMod.castHom (by decide : 2 ∣ 2) E) (A i j)) = f c * A i j
  rcases Slope.Coordinates.binary (A i j) with h|h <;> simp [h]

variable {R : Type} [Ring R] [Algebra k R] (ρ : R →+* Matrix J J k)

def scalar (E : Type) [Field E] [CharP E 2] := (extend E).comp ρ

theorem take_scalar (f : E →+ k) (c : E) (a : R) :
    takeEntries f (c • scalar ρ E a) = ρ (f c • a) := by
  rw [scalar,RingHom.comp_apply,recover]
  rcases Slope.Coordinates.binary (f c) with h | h <;> simp [h]

theorem in_space (U : Submodule k R) (f : E →+ k) {A : Matrix J J E}
    (h : A ∈ extSpace E (scalar ρ E) U.toAddSubgroup) :
    ∀ c : E, ∃ a ∈ U, takeEntries f (c • A) = ρ a := by
  induction h using Submodule.span_induction with
  | mem A h =>
    obtain ⟨x,hx,rfl⟩ := h
    exact fun c => ⟨f c • x,U.smul_mem _ hx,take_scalar ρ f c x⟩
  | zero => exact fun c => ⟨0,U.zero_mem,by simp⟩
  | add A B _ _ hA hB =>
    intro c
    obtain ⟨a,ha,he⟩ := hA c
    obtain ⟨b,hb,hf⟩ := hB c
    exact ⟨a+b,U.add_mem ha hb,by rw [smul_add,map_add,he,hf,map_add]⟩
  | smul c A _ hA => intro d; rw [smul_smul]; exact hA _

theorem detect {c : E} (hc : ∀ f : E →+ k, f c = 0) : c = 0 := by
  let : Algebra k E := ZMod.algebra _ _
  let b := Module.Free.chooseBasis k E
  apply b.repr.injective
  rw [map_zero]
  exact Finsupp.ext (fun i => hc (b.coord i).toAddMonoidHom)

theorem independent (E : Type) [Field E] [CharP E 2] (hρ : Function.Injective ρ) (U : Submodule k R) {d : ℕ}
    (x : Fin d → R) (hx : LinearIndependent k (fun i => U.mkQ (x i))) :
    LinearIndependent E (fun i =>
      (extSpace E (scalar ρ E) U.toAddSubgroup).mkQ (scalar ρ E (x i))) := by
  rw [linearIndependent_iff'] at hx ⊢
  intro I c he j hj
  have h : (∑ i ∈ I, c i • scalar ρ E (x i)) ∈ extSpace E (scalar ρ E) U.toAddSubgroup := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (extSpace E (scalar ρ E) U.toAddSubgroup).mkQ _ = 0
    simpa only [map_sum,map_smul] using he
  apply detect
  intro f
  obtain ⟨a,ha,hh⟩ := in_space ρ U f h 1
  rw [one_smul,map_sum] at hh
  simp only [take_scalar,← map_sum] at hh
  have hu : ∑ i ∈ I, f (c i) • x i ∈ U := (hρ hh).symm ▸ ha
  have hv : U.mkQ (∑ i ∈ I, f (c i) • x i) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hu
  rw [map_sum] at hv
  simp only [map_smul] at hv
  exact hx I (fun i => f (c i)) hv j hj

end
end UnitDistance.BinaryTower.Presentation
