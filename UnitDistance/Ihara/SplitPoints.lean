module

public import UnitDistance.Ihara.Poles
public import UnitDistance.Ihara.GenusGrowth

@[expose] public section

/-!
# Distinct points over a split place

Approximate one pole tuple. Multiplying its lift by 1/t gives a regular
function on the reciprocal chart. Its residues distinguish the desired
point from every other marked point at once.
-/
namespace UnitDistance.Ihara.Curve.Place
open Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {K : Type} [Field K] [Algebra F K]

structure Rational (v : Place K) where
  res : v.whole →+* F
  small : ∀ a : v.whole, v.ν a < 1 → res a = 0

namespace Rational
variable {v : Place K} {t : K} (r : Rational v) (h : v.Pole t)

def restrict : normalization {t⁻¹} →+* v.whole :=
  (v.loc.comp (normalization {t⁻¹}).val.toRingHom).codRestrict v.whole
    (fun z => h.regular z.property)

def eval : normalization {t⁻¹} →ₐ[F] F := overF (r.res.comp (restrict h))

theorem eval_small (x : normalization {t⁻¹}) (hx : v.ν (v.loc x) < 1) : eval r h x = 0 :=
  r.small _ hx

theorem eval_near_one (x : normalization {t⁻¹}) (hx : v.ν (v.loc x - 1) < 1) :
    eval r h x = 1 := by
  have he : eval r h (x-1) = 0 := by
    apply eval_small
    change v.ν (v.loc ((x:K) - 1)) < 1
    rwa [map_sub,map_one]
  rwa [map_sub,map_one,sub_eq_zero] at he

def infinity : {e : normalization {t⁻¹} →ₐ[F] F // e (coordinate t⁻¹) = 0} :=
  ⟨eval r h,eval_small r h _ h.small⟩

def point : Points t := Sum.inr (infinity r h)

theorem miss {z : K} (hz : t⁻¹*z ∈ other t) (he : v.part (v.loc z) = 0) :
    eval r h ⟨t⁻¹*z,hz⟩ = 0 := by
  apply eval_small
  change v.ν (v.loc (t⁻¹*z)) < 1
  rw [map_mul,map_mul]
  exact (mul_le_of_le_one_right zero_le ((v.part_zero _).mp he)).trans_lt h.small

theorem hit {z : K} (hz : t⁻¹*z ∈ other t) (he : v.part (v.loc z) = v.part (v.loc t)) :
    eval r h ⟨t⁻¹*z,hz⟩ = 1 := by
  apply eval_near_one
  change v.ν (v.loc (t⁻¹*z) - 1) < 1
  have hs : v.loc (t⁻¹*z) - 1 = v.loc t⁻¹ * (v.loc z-v.loc t) := by
    rw [map_mul,mul_sub,map_inv₀,inv_mul_cancel₀ h.nonzero]
  rw [hs,map_mul]
  exact (mul_le_of_le_one_right zero_le ((v.part_eq _ _).mp he)).trans_lt h.small

end Rational

variable {ι : Type} [Finite ι] {P : ι → Place K} {t : K}
    (hp : ∀ i, (P i).Pole t)
    (hh : ∀ z ∈ overlap t, (∀ i, (P i).ν ((P i).loc z) ≤ 1) → z ∈ other t)
    (hf : FiniteDimensional F (Space P ⧸ (affine t).map (read P)))

include hh hf

theorem distinguish (i j : ι) (hi : Rational (P i)) (hj : Rational (P j))
    (hij : i ≠ j) : hi.point (hp i) ≠ hj.point (hp j) := by
  classical
  let U := parts hp hh hf
  let b : Space P := fun a => if a = i then (P a).part ((P a).loc t) else 0
  obtain ⟨⟨z,hz⟩,he⟩ := U.approximation b
  change read P z = b at he
  have hz' : t⁻¹*z ∈ other t := by
    have hm : t⁻¹*z ∈ overlap t :=
      (normalization {t,t⁻¹}).mul_mem (other_le t (coordinate t⁻¹).property) hz
    apply (U.kernel _ hm).mp
    rw [← U.shift]
    change lowerAll hp (read P z) = 0
    rw [he]
    funext a
    change (hp a).lower (b a) = 0
    by_cases h : a = i
    · simp only [b,if_pos h,Pole.lower_apply,map_inv₀,inv_mul_cancel₀ (hp a).nonzero]
      exact ((P a).part_zero _).mpr (by simp)
    · rw [show b a = 0 from if_neg h,map_zero]
  have hei : (P i).part ((P i).loc z) = (P i).part ((P i).loc t) :=
    (congrFun he i).trans (if_pos rfl)
  have hej : (P j).part ((P j).loc z) = 0 := (congrFun he j).trans (if_neg hij.symm)
  intro h
  have hd : hi.eval (hp i) = hj.eval (hp j) := congrArg Subtype.val (Sum.inr.inj h)
  exact one_ne_zero ((hi.hit (hp i) hz' hei).symm.trans
    ((DFunLike.congr_fun hd ⟨_,hz'⟩).trans (hj.miss (hp j) hz' hej)))

def points {n : ℕ} (j : Fin n ↪ ι) (r : ∀ a, Rational (P (j a))) : Fin n ↪ Points t where
  toFun a := (r a).point (hp _)
  inj' := fun a b he => j.injective <| by
    by_contra h
    exact distinguish hp hh hf _ _ (r a) (r b) h he

include hp in
theorem witness (ht : Transcendental F t)
    (hfin : FiniteDimensional (IntermediateField.adjoin F ({t} : Set K)) K)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin F ({t} : Set K)) K)
    {n g : ℕ} (hn : 0 < n) (j : Fin n ↪ ι) (r : ∀ a, Rational (P (j a)))
    (hg : finrank F (Space P ⧸ (affine t).map (read P)) = g) :
    Witness t g n := by
  let pts := points hp hh hf j r
  obtain ⟨hfd,hrank⟩ := (parts hp hh hf).genus
  exact ⟨ht,hfin,hsep,constant_field (pts ⟨0,hn⟩),hfd,hrank.trans hg,⟨pts⟩⟩

end
end UnitDistance.Ihara.Curve.Place
