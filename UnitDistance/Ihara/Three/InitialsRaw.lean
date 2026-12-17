module

public import UnitDistance.BinaryTower.RawEval
public import UnitDistance.BinaryTower.Anchors

@[expose] public section

/-!
# The quartic and first fractional polynomials through degree five

At this precision we can expand the two short raw coefficient requests
directly. Cancel a pair of equal words as soon as a repetition is found.
The recorded words are in the original multiplication order.
-/
namespace UnitDistance.Ihara.Three.PairInitial
open UnitDistance.BinaryTower Slope Trace.Raw Trace.Raw.Code
open Slope.Weights (shiftLetters)
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
noncomputable section

private def toggle (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b::l => if a=b then l else b::toggle a l

private def short (p : List ℕ) := p.foldr toggle []

private theorem quartic_words :
    (short (raw 130 (2^4) 64 5)).reverse.map letters =
      [[4,4,4,4], [4,4,3,3,4], [4,4,4,3,3], [4,3,4,4,3], [3,4,4,3,4]] := by
  decide +kernel

private theorem fractional_words :
    (short (raw 226 (2^5) 112 5)).reverse.map letters =
      [[4,5,5,4,4], [4,4,5,5,4], [5,5,4,4,4], [4,4,4,5,5]] := by
  decide +kernel

variable {R : Type} [Ring R] [CharP R 2] {W : ℕ → AddSubgroup R} {x : ℕ → R}

private theorem toggle_sum (x : ℕ → R) (a : ℕ) (l : List ℕ) :
    evaluate x (toggle a l) = Code.read x a + evaluate x l := by
  induction l with
  | nil => simp [toggle,evaluate]
  | cons b l ih =>
    by_cases h : a=b
    · simp only [toggle,h,↓reduceIte,evaluate,List.map_cons,List.sum_cons,← add_assoc,
        Slope.twice,zero_add]
    · unfold evaluate at *
      simp only [toggle,ite_eq_right h,List.map_cons,List.sum_cons,ih,add_left_comm]

private theorem short_sum (x : ℕ → R) (l : List ℕ) :
    ((short l).reverse.map letters |>.map (fun r => (r.map x).prod)).sum = evaluate x l := by
  have he : evaluate x (short l) = evaluate x l := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      change evaluate x (toggle a (short l)) = _
      rw [toggle_sum,ih]
      rfl
  rw [List.map_map,List.map_reverse,List.sum_reverse]
  exact he

def quartic (a b : R) : R :=
  let z := a^2*b-b*a^2
  a^4 + (a*(z*b) - (z*b)*a)

def fractional (a b : R) : R :=
  let z := a^2*b-b*a^2
  let w := z*b-b*z
  w*b-b*w

private theorem small_quartic (g : Weights W x) :
    quartic (x 4) (x 3) - qc x (2^4) 64 ∈ W 6 := by
  have h := raw_value g 4 64 5 130 (by decide) (by decide)
  rw [← short_sum,quartic_words,qc_value _ (by positivity)] at h
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    List.sum_cons,List.sum_nil,add_zero] at h
  have he : quartic (x 4) (x 3) =
      x 4*(x 4*(x 4*x 4)) + (x 4*(x 4*(x 3*(x 3*x 4))) +
      (x 4*(x 4*(x 4*(x 3*x 3))) + (x 4*(x 3*(x 4*(x 4*x 3))) +
       x 3*(x 4*(x 4*(x 3*x 4)))))) := by
    simp only [quartic,CharTwo.sub_eq_add,add_mul,mul_add,pow_succ,pow_zero,
      one_mul,mul_assoc]
    abel
  rw [he]
  exact h

private theorem small_fractional (g : Weights W x) :
    fractional (x 5) (x 4) - qc x (2^5) 112 ∈ W 6 := by
  have h := raw_value g 5 112 5 226 (by decide) (by decide)
  rw [← short_sum,fractional_words,qc_value _ (by positivity)] at h
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    List.sum_cons,List.sum_nil,add_zero] at h
  have he : fractional (x 5) (x 4) =
      x 4*(x 5*(x 5*(x 4*x 4))) + (x 4*(x 4*(x 5*(x 5*x 4))) +
      (x 5*(x 5*(x 4*(x 4*x 4))) + x 4*(x 4*(x 4*(x 5*x 5))))) := by
    have hm : (x 5^2*x 4-x 4*x 5^2)*x 4-x 4*(x 5^2*x 4-x 4*x 5^2) =
        x 5^2*x 4^2 + x 4^2*x 5^2 := by
      simp only [CharTwo.sub_eq_add,add_mul,mul_add,pow_two,mul_assoc]
      rw [add_assoc,← add_assoc (x 4*(x 5*(x 5*x 4))),Slope.twice,zero_add]
    unfold fractional
    dsimp only
    rw [hm]
    simp only [CharTwo.sub_eq_add,add_mul,mul_add,pow_two,mul_assoc]
    abel
  rw [he]
  exact h

variable {L : ℕ}

theorem quartic_at (g : Weights W x) (hL : 4 ≤ L) :
    quartic (x L) (x (L-1)) - atScale x L 0 4 ∈ W 6 := by
  have h := small_quartic (g.shifted (L-4))
  simp only [shiftLetters,show 4+(L-4)=L by omega,show 3+(L-4)=L-1 by omega] at h
  have hs := g.scale_many (b:=64) (k:=4) (by decide) (by decide) (2^4) (L-4)
  rw [show 2^(L-4)*64 = 2^L*4 by
    rw [show 64 = 2^4*4 by decide,← mul_assoc,← pow_add,Nat.sub_add_cancel hL],
    ← pow_add,Nat.sub_add_cancel hL] at hs
  have hh := (W 6).sub_mem h hs
  rw [sub_sub_sub_cancel_right] at hh
  exact hh

theorem fractional_at (g : Weights W x) (hL : 4 ≤ L) :
    fractional (x (L+1)) (x L) - atScale x L 1 7 ∈ W 6 := by
  have h := small_fractional (g.shifted (L-4))
  simp only [shiftLetters,show 4+(L-4)=L by omega,show 5+(L-4)=L+1 by omega] at h
  have hs := g.scale_many (b:=112) (k:=4) (by decide) (by decide) (2^5) (L-4)
  rw [show 2^(L-4)*112 = 2^L*7 by
    rw [show 112 = 2^4*7 by decide,← mul_assoc,← pow_add,Nat.sub_add_cancel hL],
    ← pow_add,show L-4+5=L+1 by omega] at hs
  have hh := (W 6).sub_mem h hs
  rw [sub_sub_sub_cancel_right] at hh
  exact hh

end
end UnitDistance.Ihara.Three.PairInitial
