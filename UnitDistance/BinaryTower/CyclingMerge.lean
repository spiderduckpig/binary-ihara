module

public import UnitDistance.BinaryTower.CyclingLift

@[expose] public section

/-! The two commuting copies give a map on the crossed quotient, carrying the full clock and alphabet to the fused ones. -/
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

open Slope.Fusion
theorem also {y : ℕ → R} (φ : R →+* S) (h : Anchors C y L) :
    Anchors C (φ ∘ y) L := by
  rw [law]
  intro i j m hl
  rw [← scale_map,(law _ _ _).mp h i j m hl,map_zero]

theorem both {a b : S} (h₁ : a^H=1) (h₂ : b^H=1) (h : Commute a b) :
    (a*b)^H=1 := by rw [h.mul_pow,h₁,h₂,one_mul]

theorem through {y : ℕ → S} {u : S} (hp : 0 < H) (hc : u^H=1)
    (h : ∀ i, u * y (i+(d+1)) = y i * u) (i : ℕ) :
    y (i+(d+1)) = rotate hp (x:=points d y u) (by rw [points_clock d,hc]) (y i) := by
  have ht := turn hp (x:=points d y u) (by rw [points_clock d,hc]) i
  rwa [determine d hp hc h] at ht

variable [Algebra k R] [Algebra k S] [CharP S 2]
variable {x : Fin (d+2) → R} {l r' : R →ₐ[k] S} {W : ℕ → AddSubgroup S}

theorem fuse (hp : 0 < H) (hc : clock x ^ H = 1) (he : Anchors C (orbit H x) L)
    (g : Weights W (l ∘ orbit H x)) (g₂ : Weights W (r' ∘ orbit H x))
    (hn : W (L+1) = ⊥) (hm : ∀ a b, Commute (l a) (r' b))
    (hl : l (x (Fin.last (d+1))) ∈ W 1) (hr : r' (x (Fin.last (d+1))) ∈ W 1) :
    ∃ δ : D d C L H →ₐ[k] S,
      δ ∘ orbit H (letters d C L H) =
        merge L ((d+1)*H) (l ∘ orbit H x) (r' ∘ orbit H x) ∧
      δ (clock (letters d C L H)) = l (clock x) * r' (clock x) := by
  let y := l ∘ orbit H x
  let z := r' ∘ orbit H x
  let v := l (clock x) * r' (clock x)
  have hv : v^H=1 := both (by rw [← map_pow,hc,map_one]) (by rw [← map_pow,hc,map_one]) (hm _ _)
  have hy (i : ℕ) : v * y (i+(d+1)) = y i * v := by
    dsimp only [v,y,Function.comp_apply]
    rw [mul_assoc,← (hm _ _).eq,← mul_assoc,← map_mul,shifts hp hc,map_mul,mul_assoc]
  have hz (i : ℕ) : v * z (i+(d+1)) = z i * v := by
    dsimp only [v,z,Function.comp_apply]
    rw [mul_assoc,← map_mul,shifts hp hc,map_mul,← mul_assoc,(hm _ _).eq,mul_assoc]
  have hh : 0 < (d+1)*H := by positivity
  let w := merge L ((d+1)*H) y z
  have hh₁ : Weights W w := Slope.Fusion.weights g g₂ _
  have he' : Anchors C w L :=
    merged (separated l.toRingHom r'.toRingHom (fun a b => hm a b) _ _)
      (also l.toRingHom he) (also r'.toRingHom he) g g₂ hn hh
  let t := points d y v
  have ht : clock t ^ H = 1 := by rw [show clock t = v from points_clock d _ _,hv]
  have hz' (i : ℕ) : z (i+(d+1)) = rotate hp ht (z i) := by
    have h := through d hp hv hz i
    change z (i+(d+1)) = clock (points d z v)^(H-1)*z i*clock (points d z v) at h
    change z (i+(d+1)) = clock (points d y v)^(H-1)*z i*clock (points d y v)
    rw [points_clock] at h ⊢
    exact h
  have hw (i : ℕ) : v * w (i+(d+1)) = w i * v := by
    have hs : w (i+(d+1)) = rotate hp ht (w i) :=
      Slope.Fusion.shift g g₂ hn hh (rotate hp ht) (through d hp hv hy) hz' i
    rw [hs]
    change v * (clock t ^ (H-1) * w i * clock t) = w i * v
    rw [show clock t = v from points_clock d _ _,← mul_assoc v (v^(H-1)*w i) v,
      ← mul_assoc v (v^(H-1)) (w i),← pow_succ' v,Nat.sub_add_cancel hp,hv,one_mul]
  have hv₂ : v-1 - (l (x (Fin.last (d+1))) + r' (x (Fin.last (d+1)))) ∈ W 2 := by
    have eq : v = 1 + (l (x (Fin.last (d+1))) + r' (x (Fin.last (d+1)))) + l (x (Fin.last (d+1))) * r' (x (Fin.last (d+1))) := by
      simp only [v,clock,map_add,map_one,mul_add,add_mul,one_mul,mul_one]
      abel
    rw [eq,show (1 + (l (x (Fin.last (d+1))) + r' (x (Fin.last (d+1)))) + l (x (Fin.last (d+1))) * r' (x (Fin.last (d+1)))) - 1 -
      (l (x (Fin.last (d+1))) + r' (x (Fin.last (d+1)))) = l (x (Fin.last (d+1))) * r' (x (Fin.last (d+1))) by abel]
    exact g.mul hl hr
  have hv₁ : v-1 ∈ W 1 := by
    have hlr := (W 1).add_mem (g.anti (by decide : 1 ≤ 2) hv₂) ((W 1).add_mem hl hr)
    rwa [sub_add_cancel] at hlr
  obtain ⟨δ,hδ⟩ := lift_to d hh₁ hn he' hv₁ hw hv hp le_rfl
  have eq : δ.toRingHom ∘ letters d C L H = points d w v := funext hδ
  refine ⟨δ,?_,?_⟩
  · exact (mapped δ.toRingHom (letters d C L H)).trans (by
      rw [eq,determine d hp hv hw])
  · rw [clock,map_add,map_one,hδ]
    exact points_clock d w v

end Cycling

end
end UnitDistance.BinaryTower.Presentation
