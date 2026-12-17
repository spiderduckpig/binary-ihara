module

public import UnitDistance.Ihara.Three.Flags

@[expose] public section

/-!
# Dimensions and right multiplication of graded coefficient spaces

We work with preimages of subspaces of the associated graded algebra.
In a layer, adjoining the next filtration step after mapping a nested
pair of spaces cannot increase the difference of their dimensions.
-/

namespace UnitDistance.Ihara.Three
open Module Finset
noncomputable section
set_option autoImplicit false

variable {k B : Type} [Field k] [Ring B] [Algebra k B]
  {F U V : Flag k B} {d i n m : ℕ} {x y : B} {t : ℚ}

theorem valid_self (hF : Ranks.Filtered F) : Valid F F :=
  fun n => ⟨hF.anti (Nat.le_succ n), le_rfl⟩

theorem left_self (hF : Ranks.Filtered F) : Left F F :=
  fun hx hy => hF.mul hx hy

theorem Valid.le (hU : Valid F U) : U ≤ F := fun n => (hU n).2

theorem Valid.sup (hU : Valid F U) (hV : Valid F V) : Valid F (U ⊔ V) :=
  fun n => ⟨(hU n).1.trans le_sup_left, sup_le (hU n).2 (hV n).2⟩

theorem Valid.inf (hU : Valid F U) (hV : Valid F V) : Valid F (U ⊓ V) :=
  fun n => ⟨le_inf (hU n).1 (hV n).1, inf_le_left.trans (hU n).2⟩

theorem Left.sup (hU : Left F U) (hV : Left F V) : Left F (U ⊔ V) := by
  intro i j a b ha hb
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hb
  rw [mul_add]
  exact Submodule.mem_sup.mpr ⟨_, hU ha hu, _, hV ha hv, rfl⟩

theorem Left.inf (hU : Left F U) (hV : Left F V) : Left F (U ⊓ V) := by
  intro i j a b ha hb
  exact ⟨hU ha hb.1, hV ha hb.2⟩

theorem right_base (F U : Flag k B) (d : ℕ) (x : B) (n : ℕ) :
    F (n+1) ≤ right F U d x n := le_sup_left

theorem mul_mem_right (F : Flag k B) (d : ℕ) (x : B) (hy : y ∈ U i) :
    y*x ∈ right F U d x (i+d) := by
  rw [right, ite_eq_left (Nat.le_add_left d i), Nat.add_sub_cancel]
  exact Submodule.mem_sup_right ⟨y, hy, rfl⟩

theorem right_le (hV : Valid F V) (h : ∀ i y, y ∈ U i → y*x ∈ V (i+d)) :
    right F U d x ≤ V := by
  intro n
  rw [right]
  refine sup_le (hV n).1 ?_
  split
  · rename_i hn
    rintro _ ⟨z, hz, rfl⟩
    have hz' := h _ _ hz
    rw [Nat.sub_add_cancel hn] at hz'
    exact hz'
  · exact bot_le

theorem mem_right_iff (F U : Flag k B) (x : B) (h : d ≤ n) :
    y ∈ right F U d x n ↔ ∃ z ∈ U (n-d), y-z*x ∈ F (n+1) := by
  rw [right, ite_eq_left h, Submodule.mem_sup]
  constructor
  · rintro ⟨a, ha, _, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, by change a + z*x - z*x ∈ _; rwa [add_sub_cancel_right]⟩
  · rintro ⟨z, hz, hm⟩
    exact ⟨_, hm, _, ⟨z, hz, rfl⟩, sub_add_cancel _ _⟩

theorem right_mono (F : Flag k B) (d : ℕ) (x : B) (h : U ≤ V) :
    right F U d x ≤ right F V d x := by
  intro n
  simp only [right]
  refine sup_le_sup_left ?_ _
  split
  · exact Submodule.map_mono (h _)
  · exact le_rfl

theorem right_sup (F U V : Flag k B) (d : ℕ) (x : B) :
    right F (U ⊔ V) d x = right F U d x ⊔ right F V d x := by
  funext n
  simp only [right, Pi.sup_apply]
  split
  · rw [Submodule.map_sup, sup_sup_sup_comm, sup_idem]
  · rw [sup_idem]

theorem Valid.right (hU : Valid F U) (hF : Ranks.Filtered F) (hx : x ∈ F d) :
    Valid F (right F U d x) := by
  have h := right_le (U := U) (x := x) (d := d) (valid_self hF)
    (fun i _ hy => hF.mul (hU.le i hy) hx)
  exact fun n => ⟨right_base F U d x n, h n⟩

theorem Left.right (hU : Left F U) (hF : Ranks.Filtered F) (d : ℕ) (x : B) :
    Left F (right F U d x) := by
  intro i j a b ha hb
  by_cases hj : d ≤ j
  · obtain ⟨z, hz, he⟩ := (mem_right_iff F U x hj).mp hb
    refine (mem_right_iff F U x (hj.trans (Nat.le_add_left j i))).mpr ⟨a*z, ?_, ?_⟩
    · rw [Nat.add_sub_assoc hj]
      exact hU ha hz
    · rw [mul_assoc, ← mul_sub, Nat.add_assoc]
      exact hF.mul ha he
  · rw [Three.right, ite_eq_right hj, sup_bot_eq] at hb
    apply right_base F U d x _
    rw [Nat.add_assoc]
    exact hF.mul ha hb

theorem valid_ideal (hF : Ranks.Filtered F) (hx : x ∈ F d) :
    Valid F (ideal F d x) := (valid_self hF).right hF hx

theorem left_ideal (hF : Ranks.Filtered F) (d : ℕ) (x : B) :
    Left F (ideal F d x) := Left.right (left_self hF) hF d x

variable [FiniteDimensional k B]

theorem sz_mono (F : Flag k B) (m : ℕ) (ht : 0 ≤ t) (h : U ≤ V) :
    sz F t m U ≤ sz F t m V := by
  apply sum_le_sum
  intro n _
  exact mul_le_mul_of_nonneg_left (sub_le_sub (Ranks.dim_mono (h n)) le_rfl)
    (pow_nonneg ht _)

theorem sz_nonneg (ht : 0 ≤ t) (hU : Valid F U) : 0 ≤ sz F t m U := by
  apply sum_nonneg
  intro n _
  exact mul_nonneg (pow_nonneg ht _) (sub_nonneg.mpr (Ranks.dim_mono (hU n).1))

theorem sz_sup_add_inf (F : Flag k B) (t : ℚ) (m : ℕ) (U V : Flag k B) :
    sz F t m (U ⊔ V) + sz F t m (U ⊓ V) = sz F t m U + sz F t m V := by
  simp only [sz, ← sum_add_distrib, Pi.sup_apply, Pi.inf_apply]
  refine sum_congr rfl fun n _ => ?_
  rw [← mul_add, ← mul_add]
  congr 1
  have h := Ranks.dim_sup (U n) (V n)
  unfold Ranks.dim at h
  linarith only [h]

/-- Adjoining a common summand contracts the difference of nested spaces. -/
theorem sz_sup_sub_le (F : Flag k B) (m : ℕ) (W : Flag k B) (ht : 0 ≤ t) (h : U ≤ V) :
    sz F t m (V ⊔ W) - sz F t m (U ⊔ W) ≤ sz F t m V - sz F t m U := by
  linarith only [sz_mono F m ht (inf_le_inf_right W h), sz_sup_add_inf F t m V W,
    sz_sup_add_inf F t m U W]

/-- The terminal weight in the definition of mass makes this identity valid
at every cutoff, even before the filtration terminates. -/
theorem sz_self_of_ne_zero (hF : Ranks.Filtered F) (ht : t ≠ 0) (m : ℕ) :
    sz F t m F = Ranks.hilbert F t m := by
  rw [Ranks.hilbert, eq_div_iff ht]
  unfold sz
  induction m with
  | zero =>
    simp [_root_.Ihara.mass, Ranks.size_eq, hF.whole, Ranks.dim_top]
  | succ m ih =>
    rw [sum_range_succ, add_mul, ih, _root_.Ihara.mass_step, Ranks.size_eq,
      Ranks.size_eq, Ranks.dim, Ranks.dim, pow_succ]
    ring

theorem sz_self (hF : Ranks.Filtered F) (ht : 0 < t) (_hm : F m = ⊥) :
    sz F t m F = Ranks.hilbert F t m :=
  sz_self_of_ne_zero hF ht.ne' m

omit [FiniteDimensional k B] in
/-- Difference of two flag sizes, with the reference layer canceled. -/
theorem sz_sub (F : Flag k B) (t : ℚ) (m : ℕ) (U V : Flag k B) :
    sz F t m V - sz F t m U =
    ∑ n ∈ range m, t^n * (Ranks.dim (V n) - Ranks.dim (U n)) := by
  simp only [sz, ← sum_sub_distrib, ← mul_sub, sub_sub_sub_cancel_right, Ranks.dim]

/-- The kernel of the induced map is cut out by the common comap in each
source. The bigger source has the bigger kernel. -/
theorem dim_map_sub_le (D : Submodule k B) (f : B →ₗ[k] B)
    {A C : Submodule k B} (h : A ≤ C) :
    Ranks.dim (D ⊔ C.map f) - Ranks.dim (D ⊔ A.map f) ≤ Ranks.dim C - Ranks.dim A := by
  have hker := Ranks.dim_mono (inf_le_inf_right (D.comap f) h)
  linarith only [hker, Ranks.new_dim D C f, Ranks.new_dim D A f]

/-- Shifting the target cutoff by d includes every source layer once. -/
theorem sz_right_sub_shift (F : Flag k B) (m d : ℕ) (x : B) (ht : 0 ≤ t) (h : U ≤ V) :
    sz F t (m+d) (right F V d x) - sz F t (m+d) (right F U d x) ≤
      t^d * (sz F t m V - sz F t m U) := by
  rw [sz_sub, sz_sub]
  induction m with
  | zero =>
    rw [Nat.zero_add, range_zero, sum_empty, mul_zero]
    apply le_of_eq
    refine sum_eq_zero fun n hn => ?_
    simp only [right, ite_eq_right (not_le.mpr (mem_range.mp hn)), sub_self, mul_zero]
  | succ m ih =>
    rw [Nat.succ_add, sum_range_succ, sum_range_succ, mul_add]
    refine add_le_add ih ?_
    rw [right, right, ite_eq_left (Nat.le_add_left d m), ite_eq_left (Nat.le_add_left d m),
      Nat.add_sub_cancel, pow_add, ← mul_assoc, mul_comm (t^d)]
    exact mul_le_mul_of_nonneg_left (dim_map_sub_le _ _ (h m))
      (mul_nonneg (pow_nonneg ht _) (pow_nonneg ht _))

/-- A fixed cutoff drops a nonnegative tail compared to the shifted cutoff. -/
theorem sz_right_sub_le_pow (F : Flag k B) (m d : ℕ) (x : B) (ht : 0 ≤ t) (h : U ≤ V) :
    sz F t m (right F V d x) - sz F t m (right F U d x) ≤
      t^d * (sz F t m V - sz F t m U) := by
  refine le_trans ?_ (sz_right_sub_shift F m d x ht h)
  rw [sz_sub, sz_sub]
  apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_right m d))
  intro n _ _
  exact mul_nonneg (pow_nonneg ht n) (sub_nonneg.mpr
    (Ranks.dim_mono (right_mono F d x h n)))

theorem sz_right_sub_le (F : Flag k B) (m : ℕ) (x : B) (ht : 0 ≤ t) (h : U ≤ V) :
    sz F t m (right F V 1 x) - sz F t m (right F U 1 x) ≤ t * (sz F t m V - sz F t m U) := by
  simpa only [pow_one] using sz_right_sub_le_pow F m 1 x ht h

end
end UnitDistance.Ihara.Three
