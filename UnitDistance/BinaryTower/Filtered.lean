module

public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
# Filtered ranks from individual cancellation witnesses

Project a family of rows to each quotient by the next filtration step.
If a row lies in an earlier span modulo a deeper step, it can be left
out in all projections of smaller degree. The order need only be
well-founded. In particular the argument needs no strictness of the
row map and no common basis compatible with its different kernels.
-/

namespace UnitDistance.BinaryTower.Filtered
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Module Submodule

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]

def visible (W : ℕ → Submodule K V) (x : I → V) (n : ℕ) :=
  finrank K (span K (Set.range (fun i => (W (n+1)).mkQ (x i))))

def Raises (W : ℕ → Submodule K V) (x : I → V) (before : I → I → Prop)
    (d : I → ℕ) : Prop :=
  ∀ i, x i ∈ W (d i) ⊔ span K (x '' {j | before j i})

theorem Raises.weaken {W : ℕ → Submodule K V} {x : I → V} {before : I → I → Prop}
    {d e : I → ℕ} (h : Raises W x before d) (hw : Antitone W) (he : ∀ i, e i ≤ d i) :
    Raises W x before e :=
  fun i => (sup_le_sup_right (hw (he i)) _) (h i)

theorem Raises.bound {W : ℕ → Submodule K V} {x : I → V} {before : I → I → Prop}
    {d : I → ℕ} (h : Raises W x before d) (hw : Antitone W) (wf : WellFounded before)
    (n : ℕ) :
    span K (Set.range (fun i => (W (n+1)).mkQ (x i))) ≤
    span K (Set.range (fun i : {i // d i ≤ n} => (W (n+1)).mkQ (x i.val))) := by
  let L := (W (n+1)).mkQ
  let U := span K (Set.range (fun i : {i // d i ≤ n} => L (x i.val)))
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  change L (x i) ∈ U
  induction i using wf.induction with
  | h i ih =>
    by_cases hi : d i ≤ n
    · exact subset_span ⟨⟨i,hi⟩,rfl⟩
    · have hu : span K (x '' {j | before j i}) ≤ U.comap L := by
        apply span_le.mpr
        rintro _ ⟨j,hj,rfl⟩
        exact ih j hj
      have hz : W (d i) ≤ U.comap L := by
        intro v hv
        have hv' : v ∈ W (n+1) := hw (by omega) hv
        change L v ∈ U
        have he : L v = 0 := Submodule.Quotient.mk_eq_zero _ |>.mpr hv'
        rw [he]
        exact U.zero_mem
      exact (sup_le hz hu : W (d i) ⊔ _ ≤ U.comap L) (h i)

theorem Raises.visible_le [Fintype I] {W : ℕ → Submodule K V} {x : I → V}
    {before : I → I → Prop} {d : I → ℕ} (h : Raises W x before d)
    (hw : Antitone W) (wf : WellFounded before) (n : ℕ) :
    (visible W x n : ℚ) ≤ ∑ i, if d i ≤ n then (1:ℚ) else 0 := by
  let b : {i // d i ≤ n} → V ⧸ W (n+1) := fun i => (W (n+1)).mkQ (x i.val)
  let _ : Module.Finite K (span K (Set.range b)) :=
    Module.Finite.span_of_finite K (Set.finite_range _)
  have hp : visible W x n ≤ Fintype.card {i // d i ≤ n} :=
    (Submodule.finrank_mono (h.bound hw wf n)).trans (finrank_range_le_card b)
  have he : (Fintype.card {i // d i ≤ n} : ℚ) =
      ∑ i, if d i ≤ n then (1:ℚ) else 0 := by
    classical
    simp [Fintype.card_subtype]
  rw [← he]
  exact_mod_cast hp

def mass (t : ℚ) (M : ℕ) (dims : ℕ → ℕ) :=
  (1-t) * ∑ n ∈ Finset.range M, t^n * (dims n : ℚ)

theorem delay_sum (t : ℚ) (d M : ℕ) :
    (1-t) * (∑ n ∈ Finset.range M, t^n * if d ≤ n then (1:ℚ) else 0) =
      if d ≤ M then t^d - t^M else 0 := by
  induction M with
  | zero => by_cases hd : d = 0 <;> simp [hd]
  | succ M ih =>
    rw [Finset.sum_range_succ,mul_add,ih,pow_succ]
    by_cases hd : d ≤ M
    · simp only [hd, show d ≤ M+1 by omega, ↓reduceIte]
      ring
    · by_cases he : d = M+1
      · subst d
        simp [pow_succ]
      · simp [hd, show ¬d ≤ M+1 by omega]

theorem Raises.mass_le [Fintype I] {W : ℕ → Submodule K V} {x : I → V}
    {before : I → I → Prop} {d : I → ℕ} (h : Raises W x before d)
    (hw : Antitone W) (wf : WellFounded before) {t : ℚ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (M : ℕ) : mass t M (visible W x) ≤ ∑ i, t^(d i) := by
  unfold mass
  calc
    _ ≤ (1-t) * (∑ n ∈ Finset.range M, t^n * ∑ i, if d i ≤ n then (1:ℚ) else 0) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact Finset.sum_le_sum fun n _ =>
        mul_le_mul_of_nonneg_left (h.visible_le hw wf n) (pow_nonneg ht _)
    _ ≤ _ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.mul_sum,delay_sum]
      split
      · exact sub_le_self _ (pow_nonneg ht _)
      · exact pow_nonneg ht _

theorem delay_price (t : ℚ) (a r : ℕ) :
    t^(a+r) = t^a - (1-t)*(∑ j ∈ Finset.range r, t^(a+j)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ,Nat.add_succ,pow_succ]
    linear_combination ih

theorem raised_discount [Fintype I] {W : ℕ → Submodule K V} {x : I → V}
    {before : I → I → Prop} {a r : I → ℕ} (h : Raises W x before (fun i => a i + r i))
    (hw : Antitone W) (wf : WellFounded before) {t : ℚ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (M : ℕ) : mass t M (visible W x) ≤
      (∑ i, t^(a i)) - (1-t)*(∑ i, ∑ j ∈ Finset.range (r i), t^(a i+j)) := by
  apply (h.mass_le hw wf ht hu M).trans
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => delay_price _ _ _)

end
end UnitDistance.BinaryTower.Filtered
