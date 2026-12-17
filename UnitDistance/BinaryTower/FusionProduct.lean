module

public import UnitDistance.BinaryTower.Anchors
public import UnitDistance.BinaryTower.MapSeries

@[expose] public section

/-! Products of commuting one-sided series. At sufficiently divisible
weights they obey the exact slope bound even before normalization. -/
namespace UnitDistance.BinaryTower.Slope.Fusion
open PowerSeries Finset Trace.Raw Weights
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
variable {R : Type*} [Ring R] [CharP R 2]
    {W : ℕ → AddSubgroup R} {x y : ℕ → R} {C : Cut} {L : ℕ}

def separate (x y : ℕ → R) : Prop :=
  ∀ a i j, pc x i * value (series y) a j = value (series y) a j * pc x i

theorem separated {S T : Type*} [Ring S] [Ring T]
    (f : S →+* R) (g : T →+* R) (h : ∀ v w, f v * g w = g w * f v)
    (x : ℕ → S) (y : ℕ → T) : separate (f ∘ x) (g ∘ y) := by
  intro a i j
  by_cases ha : 0 < a
  · rw [qc_value _ ha,← map_qc,← map_pc]
    exact h _ _
  rw [show a=0 by omega,value,flow_zero,coeff_one]
  split <;> simp

theorem commute_flow (h : separate x y) (a : ℕ) :
    (series x).val * flow (series y) a = flow (series y) a * (series x).val := by
  apply PowerSeries.ext; intro b
  rw [coeff_mul,coeff_mul]
  refine sum_bij' (fun ij _ => (ij.2,ij.1)) (fun ij _ => (ij.2,ij.1)) ?_ ?_ ?_ ?_ ?_
  · exact fun i hi => mem_antidiagonal.mpr ((add_comm _ _).trans (mem_antidiagonal.mp hi))
  · exact fun i hi => mem_antidiagonal.mpr ((add_comm _ _).trans (mem_antidiagonal.mp hi))
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · intro i _
    simp only [pc_coeff]
    exact h _ _ _

def product (x y : ℕ → R) := series x * series y

theorem flow_product (h : separate x y) (a : ℕ) :
    flow (product x y) a =
      ∑ ij ∈ antidiagonal a, flow (series x) ij.1 * flow (series y) ij.2 := by
  have he : (product x y).val = (series x).val * (series y).val := rfl
  apply (Units.mul_left_inj (product x y)).mp
  rw [flow_right,he,D_mul,Finset.sum_mul]
  apply sum_congr rfl
  intro ij _
  rw [← mul_assoc,mul_assoc _ (flow (series y) _),← commute_flow h,
    ← mul_assoc,flow_right,mul_assoc,flow_right]

theorem value_product (h : separate x y) (a b : ℕ) :
    value (product x y) a b =
    ∑ ij ∈ antidiagonal a, ∑ pq ∈ antidiagonal b,
      value (series x) ij.1 pq.1 * value (series y) ij.2 pq.2 := by
  simp only [value,flow_product h,map_sum,coeff_mul]

def far (L : ℕ) := L+1+L*L+L

theorem high (hx : Anchors C x L) (gx : Weights W x) (hn : W (L+1) = ⊥)
    {a b : ℕ} (hd : 2^(L+1+L*L) ∣ b) (hs : C.a*a < C.b*b) :
    value (series x) a b = 0 := by
  by_cases ha : 0 < a
  · have h := (hx.window gx hn).high L a b ha hd hs
    rwa [hn,AddSubgroup.mem_bot] at h
  have hb : b ≠ 0 := by intro h; rw [h,mul_zero] at hs; omega
  rw [show a=0 by omega,value,flow_zero,coeff_one,ite_eq_right hb]

theorem high_product (h : separate x y) (hx : Anchors C x L) (hy : Anchors C y L)
    (gx : Weights W x) (gy : Weights W y) (hn : W (L+1) = ⊥) {a b : ℕ}
    (hd : 2^far L ∣ b) (hs : C.a*a < C.b*b) :
    value (product x y) a b = 0 := by
  rw [value_product h]
  apply sum_eq_zero
  intro ij hij
  apply sum_eq_zero
  intro pq hpq
  have ha := mem_antidiagonal.mp hij
  have hb := mem_antidiagonal.mp hpq
  by_cases ht : ones pq.1 + ones pq.2 ≤ L
  · rw [← hb] at hd
    obtain ⟨h₁,h₂⟩ := carry (k:=L+1+L*L) hd ht
    by_cases hi : C.a*ij.1 < C.b*pq.1
    · rw [high hx gx hn h₁ hi,zero_mul]
    have hj : C.a*ij.2 < C.b*pq.2 := by
      rw [← ha,← hb,mul_add,mul_add] at hs
      omega
    rw [high hy gy hn h₂ hj,mul_zero]
  have hu := gx.anti (show L+1 ≤ ones pq.1 + ones pq.2 by omega)
    (gx.mul (gx.digits ij.1 pq.1) (gy.digits ij.2 pq.2))
  rwa [hn,AddSubgroup.mem_bot] at hu

end
end UnitDistance.BinaryTower.Slope.Fusion
