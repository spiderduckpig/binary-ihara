module

public import UnitDistance.Ihara.Three.Symbols.Coordinates
public import UnitDistance.Ihara.Three.RawOrder
public import UnitDistance.Ihara.Three.InitialsForms

@[expose] public section

/-! For breaks from eleven fourths up to three every positive-index equation has order at least
five. The zeroth equation is a fourth power modulo level five even
after folding and reversing the words. -/
namespace UnitDistance.Ihara.Three.Symbols
open UnitDistance.BinaryTower Presentation
open Presentation.Cycling (idx orb_weight)
set_option autoImplicit false
set_option maxHeartbeats 250000
noncomputable section

/-- The interval between 11/4 and 3 forces another nonzero bit
below the two high bits of the remainder. -/
theorem below_three {j m : ℕ} (hj : 0 < j) (hl : 11*2^j < 4*m) (hu : m < 3*2^j) :
    5 ≤ High.weight j m := by
  have hj' : 2 ≤ j := by
    by_contra! h
    have h1 : j = 1 := by omega
    rw [h1] at hl hu
    norm_num at hl hu
    omega
  obtain ⟨i,rfl⟩ : ∃ i, j = i+2 := ⟨j-2,by omega⟩
  have he : 2^(i+2) = 2^i*4 := by rw [pow_add]; rfl
  rw [he] at hl hu
  let u := m - 2^i*11
  have ha : 0 < u := by unfold u; omega
  have hb : u < 2^i := by unfold u; omega
  have hm : m = u + 2^i*11 := by unfold u; omega
  rw [hm,weight_split i 2 u 11 hb,show High.weight 2 11 = 4 by decide +kernel]
  have h := Slope.ones_pos ha
  omega

theorem odd_shape {C : High.Cut} {j m : ℕ} (hc : 11*C.b ≤ 4*C.a)
    (hj : 0 < j) (ho : m%2 = 1)
    (hlo : C.a*2^j < C.b*m) (hhi : C.b*m ≤ C.a*(2^j+1)) :
    m = 3*2^j+1 ∨ 5 ≤ High.weight j m := by
  have hl : 11*2^j < 4*m := by
    refine Nat.lt_of_mul_lt_mul_left (show C.b*(11*2^j) < C.b*(4*m) from ?_)
    calc
      C.b*(11*2^j) = 11*C.b*2^j := by ring
      _ ≤ 4*C.a*2^j := Nat.mul_le_mul_right _ hc
      _ = 4*(C.a*2^j) := by ring
      _ < 4*(C.b*m) := Nat.mul_lt_mul_of_pos_left hlo (by decide)
      _ = C.b*(4*m) := by ring
  by_cases low : m < 3*2^j
  · exact Or.inr (below_three hj hl low)
  have hu : m < 3*(2^j+1) := by
    refine Nat.lt_of_mul_lt_mul_left (show C.b*m < C.b*(3*(2^j+1)) from ?_)
    rw [show C.b*(3*(2^j+1)) = 3*C.b*(2^j+1) by ring]
    exact hhi.trans_lt (Nat.mul_lt_mul_of_pos_right C.hi (by positivity))
  have he : 2^j%2 = 0 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [pow_succ]
    omega
  exact Or.inl (by omega)

theorem quartic_constraints (d H : ℕ) {C : High.Cut} {N : ℕ}
    (hc : 11*C.b ≤ 4*C.a) (hn : 4 ≤ N) :
    QuarticRelations (constraints d C N H) := by
  let : CharP (Free (Fin (d+2))) 2 :=
    charP_of_injective_algebraMap (algebraMap k (Free (Fin (d+2)))).injective 2
  rintro _ ⟨p,hp,rfl⟩
  rcases hp with hp | ⟨s,j,m,hlabel,rfl⟩
  · exact Or.inl (rev_level (down X (by omega : 5 ≤ N+1) hp))
  rcases hlabel with ⟨rfl,rfl⟩ | ⟨hj,ho,hl,hu,_⟩
  · exact Or.inr ⟨idx d (N+s),quartic_leading d H N s hn⟩
  apply Or.inl
  apply rev_level
  rcases odd_shape hc hj ho hl hu with rfl|hw
  · exact down X (by omega : 5 ≤ j+4) (Three.scale_depth (orb_weight X H) s N j)
  · exact down X hw (High.scale_depth (orb_weight X H) s N j m)

end
end UnitDistance.Ihara.Three.Symbols
