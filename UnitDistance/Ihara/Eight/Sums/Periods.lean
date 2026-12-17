module

public import UnitDistance.Ihara.Eight.Sums.Basic
public import UnitDistance.Ihara.Eight.Prices.Positive
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Summing complete periods

One period consists of three disjoint groups. A group includes both its
anchor and the last companion, even when the last companion shares a
level with the next anchor. Each further period costs a factor of t^10.
-/

namespace UnitDistance.Ihara.Eight.Sums
open Prices Finset
set_option autoImplicit false
set_option maxHeartbeats 800000

def group (b : Fin 3) : Finset (Fin 3 × ℕ) := {b} ×ˢ range (gap b+1)

def rows : Finset (Fin 3 × ℕ) := univ.biUnion group

/-- The first ten rows followed by exactly n complete periods. -/
def codes (n : ℕ) : Finset Code := univ.disjSum (range n ×ˢ rows)

theorem mem_rows {b : Fin 3} {a : ℕ} : (b,a) ∈ rows ↔ a ≤ gap b := by
  simp [rows,group,Nat.lt_succ_iff]

theorem mem_codes {b : Fin 3} {n N a : ℕ} :
    Sum.inr (n,b,a) ∈ codes N ↔ n < N ∧ a ≤ gap b := by
  rw [codes,inr_mem_disjSum,mem_product,mem_range,mem_rows]

theorem contained {s : Finset Code} (hv : ∀ c ∈ s, Code.valid c) :
    ∃ n, s ⊆ codes n := by
  refine ⟨(∑ v ∈ s.toRight, v.1)+1,?_⟩
  rintro (j|⟨n,b,a⟩) hc
  · simp [codes]
  · exact mem_codes.mpr ⟨Nat.lt_succ_of_le
      (single_le_sum (f:=fun v : ℕ × Fin 3 × ℕ => v.1)
        (fun _ _ => Nat.zero_le _) (mem_toRight.mpr hc)),hv _ hc⟩

theorem initial_sum :
    (∑ j : Fin 10, Code.price (.inl j)) = initialPrice t := by
  simp only [Code.price_initial]
  exact Fin.sum_univ_eq_sum_range (fun j => t^(j+4)*u t (9-j)) 10

theorem group_sum (n : ℕ) (b : Fin 3) :
    (∑ v ∈ group b, Code.price (.inr (n,v))) = t^(10*n+d b) * V t (gap b) := by
  rw [group,sum_product,sum_singleton,sum_range_succ',add_comm,
    Code.price_anchor,V,mul_add,mul_sum]
  simp only [Code.price_companion]

theorem groups_disjoint : Set.PairwiseDisjoint (↑(univ : Finset (Fin 3))) group := by
  intro b _ c _ hne
  refine disjoint_left.mpr fun v hb hc => hne ?_
  exact (mem_singleton.mp (mem_product.mp hb).1).symm.trans
    (mem_singleton.mp (mem_product.mp hc).1)

theorem period_sum (n : ℕ) :
    (∑ v ∈ rows, Code.price (.inr (n,v))) = (t^10)^n * periodPrice t := by
  rw [rows,sum_biUnion groups_disjoint]
  have he : (∑ b : Fin 3, t^(d b) * V t (gap b)) = periodPrice t := by
    rw [Fin.sum_univ_three]
    rfl
  rw [← he,mul_sum]
  exact sum_congr rfl fun b _ => by rw [group_sum,pow_add,pow_mul,mul_assoc]

def tailPrice : ℚ := periodPrice t / (1-t^10)

theorem tail_step : periodPrice t + t^10 * tailPrice = tailPrice := by
  have he : tailPrice * (1-t^10) = periodPrice t :=
    div_mul_cancel₀ _ denominator_pos.ne'
  rw [mul_sub,mul_one,mul_comm tailPrice] at he
  exact eq_sub_iff_add_eq.mp he.symm

/-- No infinite series is required. The exact residual after n periods
is the entire periodic contribution shifted by 10n. -/
theorem codes_eq (n : ℕ) :
    (∑ c ∈ codes n, Code.price c) + (t^10)^n * tailPrice = R := by
  rw [codes,sum_disjSum,initial_sum,sum_product]
  induction n with
  | zero => simp [R,price,tailPrice]
  | succ n ih =>
    rw [sum_range_succ,period_sum,pow_succ (t^10) n,
      ← add_assoc,add_assoc,mul_assoc,← mul_add,tail_step]
    exact ih

end UnitDistance.Ihara.Eight.Sums
