module

public import UnitDistance.Ihara.Three.Operators
public import UnitDistance.Ihara.Three.Reverse
public import UnitDistance.Ihara.High.CycleCore
public import UnitDistance.Ihara.Ranks.Basic

@[expose] public section

/-!
# Strict pole bounds for the reversed operators

The ordinary pole bound has a fixed additive allowance at each finite
precision. Since the upper break is strictly below three, every Taylor
order larger than this allowance has strict slope below three. All terms
of its triangular action satisfy the same estimate, independently of
the input weight.
-/
namespace UnitDistance.Ihara.Three.Operators
open UnitDistance.BinaryTower.Presentation
open UnitDistance.BinaryTower.Slope (value series)
open MulOpposite Finset
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

variable {K B : Type} [Field K] [Ring B] [Algebra K B]
variable {F : ℕ → Submodule K B} {d r L : ℕ} {C : High.Cut}

def revOrbit (r : ℕ) (x : Fin (d+2) → B) (i : ℕ) :=
  unop (Cycling.orbit (2^r) (fun j => op (x j)) i)

def Strict (x : ℕ → B) (D : ℕ) := ∀ a u, D ≤ a → 3*a ≤ u → q x a u = 0
def StrictEntry (x : ℕ → B) (D : ℕ) := ∀ a v u, D ≤ a → 3*a ≤ u → entry x a v u = 0

variable [Algebra (ZMod 2) B] {x : Fin (d+2) → B}

theorem orbit_anchors (h0 : ∀ p ∈ constraints d C L (2^r), eval x p = 0) :
    High.Anchors C (Cycling.orbit (2^r) (fun j => op (x j))) L := by
  rw [High.Cycling.law]
  intro s j m h
  have he := h0 (rev (Cycling.equation d X (2^r) L s j m))
    ⟨_,.inr ⟨s,j,m,h,rfl⟩,rfl⟩
  rw [eval_rev_equation] at he
  exact unop_injective (he.trans unop_zero.symm)

theorem orbit_terminal (h0 : ∀ p ∈ constraints d C L (2^r), eval x p = 0) :
    (level (fun j => op (x j)) (L+1)).toAddSubgroup = ⊥ := by
  let y := fun j => op (x j)
  have h : level y (L+1) = ⊥ := by
    have hm := map_level (eval y) X (L+1)
    rw [show eval y ∘ X = y from funext (eval_X y)] at hm
    rw [← hm]
    apply bot_unique
    rintro _ ⟨p,hp,rfl⟩
    exact (eval_constraints_iff x).mp h0 p (.inl hp)
  rw [show (fun j => op (x j)) = y from rfl,h]
  rfl

variable [CharP B 2]

theorem q_pole (h0 : ∀ p ∈ constraints d C L (2^r), eval x p = 0)
    {a u : ℕ} (hs : C.a*a + High.slack C (L+2) L L < C.b*u) :
    q (revOrbit r x) a u = 0 := by
  have he := (orbit_anchors h0).pole_bound (Cycling.orb_weight _ _) (orbit_terminal h0) hs
  exact (congrArg unop he).trans unop_zero

theorem entry_pole (h0 : ∀ p ∈ constraints d C L (2^r), eval x p = 0)
    {a u : ℕ} (hs : C.a*a + High.slack C (L+2) L L < C.b*u) (v : ℕ) :
    entry (revOrbit r x) a v u = 0 := by
  refine sum_eq_zero (fun h _ => ?_)
  rw [q_pole h0 (show C.a*(a-h) + High.slack C (L+2) L L < C.b*u from
    lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _) hs),ite_self]

theorem pole_ineq {a u : ℕ} (ha : High.slack C (L+2) L L < a) (hu : 3*a ≤ u) :
    C.a*a + High.slack C (L+2) L L < C.b*u := by
  have he := Nat.mul_le_mul_right a (show C.a+1 ≤ 3*C.b from C.hi)
  rw [Nat.add_mul,one_mul,Nat.mul_comm 3 C.b,Nat.mul_assoc] at he
  exact lt_of_lt_of_le (Nat.add_lt_add_left ha _) (he.trans (Nat.mul_le_mul_left _ hu))

theorem strict_of_vanish (h0 : ∀ p ∈ constraints d C L (2^r), eval x p = 0) :
    Strict (revOrbit r x) (High.slack C (L+2) L L+1) ∧
    StrictEntry (revOrbit r x) (High.slack C (L+2) L L+1) :=
  ⟨fun _ _ ha hu => q_pole h0 (pole_ineq ha hu),
    fun _ v _ ha hu => entry_pole h0 (pole_ineq ha hu) v⟩

theorem strict (_hf : Ranks.Filtered F) (_hm : F L = ⊥) (_hx : ∀ i, x i ∈ F 1)
    (h0 : ∀ p ∈ constraints d C L (2^r), eval x p = 0) :
    ∃ D, Strict (revOrbit r x) D ∧ StrictEntry (revOrbit r x) D :=
  ⟨_,strict_of_vanish h0⟩

end
end UnitDistance.Ihara.Three.Operators
