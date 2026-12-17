module

public import UnitDistance.Ihara.Three.Flags
public import UnitDistance.Ihara.Three.Reverse
public import UnitDistance.Ihara.Three.InitialsRaw
public import UnitDistance.Ihara.Wild.Forms
public import UnitDistance.Ihara.Ranks.Shapes

@[expose] public section

/-!
# Initial terms after word reversal

Keep the conjugated letters in the equation through degree five. Replacing
them by the corresponding residue letters respects the first nonzero degree
of a homogeneous expression.
-/
namespace UnitDistance.Ihara.Three
open UnitDistance.BinaryTower Presentation
open Presentation.Cycling (equation orbit idx orb_weight)
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace PairInitial

variable {K B : Type} [Field K] [Ring B] [Algebra K B] {F : Flag K B}
    {a b u v : B} {i j : ℕ}

structure Agree (F : Flag K B) (i : ℕ) (a u : B) : Prop where
  left : a ∈ F i
  right : u ∈ F i
  diff : a-u ∈ F (i+1)

theorem Agree.mul (ha : Agree F i a u) (hb : Agree F j b v)
    (hf : Ranks.Filtered F) : Agree F (i+j) (a*b) (u*v) := by
  refine ⟨hf.mul ha.left hb.left,hf.mul ha.right hb.right,?_⟩
  have h₁ := hf.mul ha.diff hb.left
  have h₂ := hf.mul ha.right hb.diff
  rw [show i+1+j=i+j+1 by omega] at h₁
  have hh := (F (i+j+1)).add_mem h₁ h₂
  rwa [sub_mul,mul_sub,sub_add_sub_cancel] at hh

theorem Agree.br (ha : Agree F i a u) (hb : Agree F j b v)
    (hf : Ranks.Filtered F) : Agree F (i+j) (bracket a b) (bracket u v) := by
  have hp := ha.mul hb hf
  have hq := hb.mul ha hf
  rw [Nat.add_comm j i] at hq
  refine ⟨(F _).sub_mem hp.left hq.left,(F _).sub_mem hp.right hq.right,?_⟩
  rw [bracket,bracket,sub_sub_sub_comm]
  exact (F _).sub_mem hp.diff hq.diff

theorem Agree.sq (ha : Agree F i a u) (hf : Ranks.Filtered F) :
    Agree F (i+i) (a^2) (u^2) := by
  rw [pow_two,pow_two]
  exact ha.mul ha hf

theorem Agree.four (ha : Agree F 1 a u) (hf : Ranks.Filtered F) :
    Agree F 4 (a^4) (u^4) := by
  rw [show 4=2*2 by decide,pow_mul,pow_mul]
  exact (ha.sq hf).sq hf

theorem Agree.z (ha : Agree F 1 a u) (hb : Agree F 1 b v)
    (hf : Ranks.Filtered F) : Agree F 3 (Z a b) (Z u v) :=
  hb.br (ha.sq hf) hf

theorem Agree.deep (ha : Agree F i a u) (h : a ∈ F (i+1)) : u ∈ F (i+1) := by
  have hu := (F _).sub_mem h ha.diff
  rwa [sub_sub_cancel] at hu

def lifted (d H t : ℕ) : Free (Fin (d+2)) := rev (orbit H X t)

theorem lifted_agree (d H t : ℕ) :
    Agree (level X) 1 (lifted d H t) (X (idx d t)) := by
  refine ⟨rev_level ((orb_weight X H).letters t),letter X _,?_⟩
  have h := rev_level (Wild.orbit_first (X (I:=Fin (d+2))) H t)
  rwa [rev_sub,rev_X] at h

theorem reversed_quartic (d H L s : ℕ) (hL : 4 ≤ L) :
    let a := lifted d H (L+s)
    let b := lifted d H (L-1+s)
    a^4 + bracket (b*Z a b) a - rev (equation d X H L s 0 4) ∈ level X 6 := by
  letI : CharP (Free (Fin (d+2))) 2 :=
    charP_of_injective_algebraMap (algebraMap k (Free (Fin (d+2)))).injective 2
  have h := quartic_at ((orb_weight (X (I:=Fin (d+2))) H).shifted s) hL
  change quartic (orbit H (X (I:=Fin (d+2))) (L+s)) (orbit H X (L-1+s)) -
    equation d X H L s 0 4 ∈ level X 6 at h
  simpa only [lifted,Z,bracket,quartic,rev_add,rev_sub,rev_mul,rev_pow] using rev_level h

theorem reversed_fractional (d H L s : ℕ) (hL : 4 ≤ L) :
    let a := lifted d H (L+1+s)
    let b := lifted d H (L+s)
    bracket b (W a b) - rev (equation d X H L s 1 7) ∈ level X 6 := by
  letI : CharP (Free (Fin (d+2))) 2 :=
    charP_of_injective_algebraMap (algebraMap k (Free (Fin (d+2)))).injective 2
  have h := fractional_at ((orb_weight (X (I:=Fin (d+2))) H).shifted s) hL
  change fractional (orbit H (X (I:=Fin (d+2))) (L+1+s)) (orbit H X (L+s)) -
    equation d X H L s 1 7 ∈ level X 6 at h
  simpa only [lifted,W,Z,bracket,fractional,rev_sub,rev_mul,rev_pow] using rev_level h

theorem quintic_mem (hf : Ranks.Filtered F) (ha : a ∈ F 1) (hb : b ∈ F 1) :
    bracket (b*Z a b) a ∈ F 5 := by
  have hu : a^2 ∈ F 2 := by rw [pow_two]; exact hf.mul ha ha
  have hz : Z a b ∈ F 3 := (F _).sub_mem (hf.mul hb hu) (hf.mul hu hb)
  have hw : b * Z a b ∈ F 4 := hf.mul hb hz
  exact (F _).sub_mem (hf.mul hw ha) (hf.mul ha hw)

end PairInitial

open PairInitial

theorem quartic_leading (d H L s : ℕ) (hL : 4 ≤ L) :
    rev (equation d X H L s 0 4) - X (idx d (L+s)) ^ 4 ∈ level X 5 := by
  have hf : Ranks.Filtered (level (X (I:=Fin (d+2)))) :=
    ⟨down X,all_words _,fun h k => Presentation.mul h k⟩
  have ha := lifted_agree d H (L+s)
  have hb := lifted_agree d H (L-1+s)
  have h₁ := (level X 5).add_mem (ha.four hf).diff (quintic_mem hf ha.left hb.left)
  have h₂ := down X (by decide : 5 ≤ 6) (reversed_quartic d H L s hL)
  have h := (level X 5).sub_mem h₁ h₂
  rw [sub_add_eq_add_sub,sub_sub_sub_cancel_left] at h
  exact h

end
end UnitDistance.Ihara.Three
