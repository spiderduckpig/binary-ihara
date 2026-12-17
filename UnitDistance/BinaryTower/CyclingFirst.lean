module

public import UnitDistance.BinaryTower.CyclingSystems
public import UnitDistance.BinaryTower.LinearLetters

@[expose] public section

/-! Clock conjugation acts trivially to first order. The first solution coordinate therefore has additive degree 2^(d+1) even at a much longer period. -/
namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 500

open scoped TensorProduct Classical
open Slope Slope.Weights Slope.Fusion Module Finset
noncomputable section
open Slope.Coordinates (Dual kills)
variable {R : Type} [Ring R] [Algebra k R] {d H L r : ℕ} {C : Cut}

theorem orbit_linear (x : Fin (d+2) → R) (hp : 0 < H) (hu : clock x ^ H = 1)
    (j : ℕ) : orbit H x j - x (idx d j) ∈ level x 2 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < d+1
    · rw [initial x j hj,show idx d j = ⟨j,by omega⟩ by
        apply Fin.ext; exact Nat.mod_eq_of_lt hj,sub_self]
      exact Submodule.zero_mem _
    obtain ⟨i,rfl⟩ : ∃ i, j = i+(d+1) := ⟨j-(d+1),by omega⟩
    have he := shifts hp hu i
    rw [clock,add_mul,mul_add,one_mul,mul_one] at he
    have h1 : orbit H x (i+(d+1)) - orbit H x i =
        orbit H x i * x (Fin.last (d+1)) - x (Fin.last (d+1)) * orbit H x (i+(d+1)) := by
      rw [sub_eq_sub_iff_add_eq_add]
      exact he.trans (add_comm _ _)
    have g := orb_weight x H
    have h2 : orbit H x (i+(d+1)) - orbit H x i ∈ level x 2 := by
      rw [h1]
      exact Submodule.sub_mem _ (mul (x:=x) (i:=1) (j:=1) (g.letters i) (letter x _))
        (mul (x:=x) (i:=1) (j:=1) (letter x _) (g.letters _))
    rw [show idx d (i+(d+1)) = idx d i by apply Fin.ext; simp [idx]]
    simpa only [sub_add_sub_cancel] using
      Submodule.add_mem (level x 2) h2 (ih i (by omega))

theorem cycle_dual (d : ℕ) (C : Cut) (hl : 0 < L) (hr : L < 2^r) :
    ∃ f : ℕ → D d C L (2^r) →+ k,
      Dual (fun n => (F d C L (2^r) n).toAddSubgroup) (alphabet d C L r) (d+1) f := by
  choose u hu using distinct _ (all_quad d C (2^r) hl)
  refine ⟨fun j => (u (idx d j)).toAddMonoidHom,fun j _ a ha => (hu _).1 ha,
    fun j _ => (hu _).2.1,?_⟩
  intro j hj i
  let x := letters d C L (2^r)
  have h := LinearMap.mem_ker.mp ((hu (idx d j)).1
    (orbit_linear x (by positivity) (unit_pow d C hl hr) i))
  rw [map_sub,sub_eq_zero] at h
  change u (idx d j) (orbit (2^r) x i) = _
  rw [h]
  exact ((hu _).2.2 _).trans (by simp [idx,Fin.ext_iff,Nat.mod_eq_of_lt hj])

theorem modulo_linear (x : Fin (d+2) → R) (hp : 0 < H) (hu : clock x ^ H = 1)
    (l : R →+ k) (hk : Slope.Coordinates.kills (fun n => (level x n).toAddSubgroup) l 2)
    (j : ℕ) : l (orbit H x (j%(d+1))) = l (orbit H x j) := by
  have h := hk _ (orbit_linear x hp hu j)
  rw [map_sub,sub_eq_zero] at h
  rw [initial _ _ (Nat.mod_lt j (Nat.succ_pos d)),h]
  rfl

end

end UnitDistance.BinaryTower.Presentation.Cycling
