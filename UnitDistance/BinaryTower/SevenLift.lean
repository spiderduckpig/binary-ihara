module

public import UnitDistance.BinaryTower.SevenRing

@[expose] public section

/-! Specialization of the crossed quotient to any compatible alphabet.
The precision and the period of the source can both be enlarged. -/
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

def points (x : ℕ → R) (u : R) (i : Fin 7) := if i.val < 6 then x i.val else u-1

theorem points_clock (x : ℕ → R) (u : R) : clock (points x u) = u := by
  rw [clock,points,ite_eq_right (by decide)]
  abel

theorem original (H : ℕ) (x : Fin 7 → R) :
    points (orbit H x) (clock x) = x := by
  funext i
  rw [points]
  split
  next h => exact six x _ h
  next h =>
    rw [show i=6 by apply Fin.ext; change i.val=6; omega,clock,add_sub_cancel_left]

theorem determine {x : ℕ → R} {u : R} (hp : 0 < H) (hc : u^H = 1)
    (hs : ∀ i, u * x (i+6) = x i * u) :
    orbit H (points x u) = x := by
  have hc' : clock (points x u)^H = 1 := by rw [points_clock,hc]
  have hu : u^(H-1) * u = 1 := by rw [← pow_succ,Nat.sub_add_cancel hp,hc]
  funext i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < 6
    · rw [six _ _ hi,points,ite_eq_left hi]
    have he := shifts hp hc' (i-6)
    rw [points_clock,ih _ (by omega : i-6 < i),← hs,Nat.sub_add_cancel (by omega)] at he
    have ht := congrArg (u^(H-1) * ·) he
    rwa [← mul_assoc,← mul_assoc,hu,one_mul,one_mul] at ht

variable [Algebra k R]

theorem specialize (z : Fin 7 → R) (hn : level z (L+1) = ⊥)
    (ha : Anchors C (orbit H z) L) :
    ∃ ψ : D C L H →ₐ[k] R, ∀ i, ψ (letters C L H i) = z i := by
  apply lift
  rintro a (hz|⟨s,j,m,h,rfl⟩)
  · have hs : eval z a ∈ (level X (L+1)).map (eval z).toLinearMap := ⟨a,hz,rfl⟩
    rw [map_level,show eval z ∘ X = z by funext i; exact eval_X z i,hn] at hs
    exact hs
  · have he := map_eq (H:=H) (L:=L) (eval z).toRingHom X s j m
    rw [show (eval z).toRingHom ∘ X = z by funext i; exact eval_X z i] at he
    exact he.trans (selected ha s h)

theorem lift_to [CharP R 2] {W : ℕ → AddSubgroup R} {x : ℕ → R} {u : R} {M : ℕ}
    (g : Weights W x) (hn : W (M+1) = ⊥) (ha : Anchors C x M) (hu : u-1 ∈ W 1)
    (hs : ∀ i, u * x (i+6) = x i * u) (hc : u^H = 1) (hp : 0 < H) (hm : M ≤ L) :
    ∃ ψ : D C L H →ₐ[k] R, ∀ i, ψ (letters C L H i) = points x u i := by
  have ht : level (points x u) (L+1) = ⊥ := by
    apply bot_unique
    intro z hz
    have hy (i : Fin 7) : points x u i ∈ W 1 := by
      rw [points]
      split
      · exact g.letters _
      · exact hu
    have hv := Periodic.respect (D:=W) (points x u)
      ⟨g.unit,g.anti,g.mul,fun _ => AddSubgroup.zero_mem _⟩ hy (L+1) hz
    have hh := g.anti (Nat.succ_le_succ hm) hv
    rw [hn,AddSubgroup.mem_bot] at hh
    exact hh
  apply specialize _ ht
  rw [determine hp hc hs]
  exact longer g hn ha hm

theorem reduce (C : Cut) {M s : ℕ} (hp : 0 < M) (hm : M ≤ L)
    (hs : M < 2^s) (hr : M < 2^r) :
    ∃ π : D C L (2^r) →ₐ[k] D C M (2^s),
      (∀ i, π (letters C L (2^r) i) = letters C M (2^s) i) ∧
      (∀ n, (F C L (2^r) n).map π.toLinearMap = F C M (2^s) n) ∧
      Function.Surjective π := by
  let := char C (2^s) hp
  have hu := killed (letters C M (2^s)) (terminal _ _ _) hr
  obtain ⟨π,hπ⟩ := lift_to (orb_weight _ _) (show (F C M (2^s) (M+1)).toAddSubgroup = ⊥ by
      rw [terminal]; rfl) (equations C hp hs)
    (by rw [clock,add_sub_cancel_left]; exact letter _ _)
    (shifts (by positivity) (unit_pow C hp hs)) hu (by positivity) hm
  rw [original] at hπ
  have e : π ∘ letters C L (2^r) = letters C M (2^s) := funext hπ
  have h (n) : (F C L (2^r) n).map π.toLinearMap = F C M (2^s) n := by
    unfold F; rw [map_level,e]
  refine ⟨π,hπ,h,?_⟩
  have h₀ := h 0
  unfold F letters at h₀
  rw [whole,whole,Submodule.map_top,LinearMap.range_eq_top] at h₀
  exact h₀

end Seven

end
end UnitDistance.BinaryTower.Presentation
