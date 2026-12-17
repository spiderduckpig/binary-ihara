module

public import UnitDistance.Ihara.Eight.Rows

@[expose] public section

/-!
# The last-letter chain rule on finitely many equations

Only the final letter of a nonempty word contributes a differentiated
factor. Each polynomial therefore has a finite cutoff for the sum over
independent columns. Taking a common cutoff on a finite set of rows
gives a filtered left-linear specialization on the whole product space.
-/

namespace UnitDistance.Ihara.Eight
open Three.Operators Ranks Finset MulOpposite
open UnitDistance.BinaryTower.Presentation
set_option autoImplicit false
noncomputable section

variable {ι B K : Type} [Ring B] [Algebra (ZMod 2) B] [Field K] [Algebra K B]
    {F : ℕ → Submodule K B}

namespace ChainRule

/-- Fold the first `N` columns using the derivatives of the substituted letters. -/
def fold (x : ι → B) (z : ℕ → Free ι) (N : ℕ) : (ℕ → B) →ₗ[B] (ι → B) where
  toFun b := ∑ j ∈ range N, b j • D x (z j)
  map_add' b c := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' a b := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,smul_sum,RingHom.id_apply]

theorem fold_apply (x : ι → B) (z : ℕ → Free ι) (N : ℕ) (b : ℕ → B) :
    fold x z N b = ∑ j ∈ range N, b j • D x (z j) := rfl

theorem fold_W (hf : Filtered F) (x : ι → B) (z : ℕ → Free ι) (N n : ℕ)
    (b : ℕ → B) (hb : b ∈ Ranks.W F n) : fold x z N b ∈ Ranks.W F n := by
  refine mem_W.mpr fun t => ?_
  simp only [fold_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact (F n).sum_mem fun j _ =>
    hf.mul (mem_W.mp hb j) (show D x (z j) t ∈ F 0 by rw [hf.whole]; trivial)

/-- Once the final letters of all words are included, increasing the
cutoff has no further effect. -/
theorem chain (x : ι → B) (z : ℕ → Free ι) (hz : ∀ j, z j ∈ level X 1) (p : Free ℕ) :
    ∃ N, ∀ n ≥ N, fold x z n (D (eval x ∘ z) p) = D x (eval z p) := by
  have hp : p ∈ level X 0 := by rw [all_words]; trivial
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨l,_,rfl⟩ := hp
    induction l using List.reverseRecOn with
    | nil => exact ⟨0,fun n _ => by simp⟩
    | append_singleton l j _ =>
      refine ⟨j+1,fun n hn => ?_⟩
      rw [append,show word X [j] = X j by simp,map_mul (eval z),eval_X]
      funext t
      simp only [fold_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,D_final]
      rw [sum_eq_single_of_mem j (mem_range.mpr hn)]
      · rw [ite_eq_left rfl,eval_word,D_product _ _ (hz j),eval_word,map_word]
      intro i _ hij
      rw [ite_eq_right hij,zero_mul]
  | zero => exact ⟨0,fun n _ => by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨N,hN⟩ := hp
    obtain ⟨M,hM⟩ := hq
    refine ⟨max N M,fun n hn => ?_⟩
    rw [map_add,map_add,map_add,map_add,hN n (le_of_max_le_left hn),hM n (le_of_max_le_right hn)]
  | smul c p _ hp =>
    obtain ⟨N,hN⟩ := hp
    refine ⟨N,fun n hn => ?_⟩
    rw [map_smul,LinearMap.map_smul_of_tower,map_smul,map_smul,hN n hn]

theorem subst_q (z : ℕ → Free ι) (a v : ℕ) : eval z (q X a v) = q z a v := by
  let _ : CharP (Free ℕ) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (Free ℕ)).injective 2
  let _ : CharP (Free ι) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (Free ι)).injective 2
  let f := RingHom.op (eval z).toRingHom
  have he : f ∘ (fun j => op (X j)) = fun j => op (z j) :=
    funext fun j => congrArg op (eval_X z j)
  have h := map_value f (fun j => op (X j)) a v
  rw [he] at h
  exact congrArg unop h

end ChainRule

/-- One left-linear map specializes all rows in a finite rectangle and
preserves every level of the ambient filtration. -/
theorem specialize (hf : Filtered F) (r : ℕ) (x : Fin 8 → B) (M V : ℕ) :
    ∃ ℓ : (ℕ → B) →ₗ[B] (Fin 8 → B),
      (∀ i ≤ M, ∀ v ≤ V, ℓ (wideD (revOrbit r x) i v) = Δ r x (2^i) v) ∧
      (∀ n, ∀ b ∈ Ranks.W F n, ℓ b ∈ Ranks.W F n) := by
  let z : ℕ → Free (Fin 8) := revOrbit r X
  have he : eval x ∘ z = revOrbit r x := funext (eval_revOrbit r x)
  choose C hC using fun i v : ℕ => ChainRule.chain x z (orbit_free r) (q X (2^i) v)
  let N := (range (M+1)).sup (fun i => (range (V+1)).sup (C i))
  refine ⟨ChainRule.fold x z N,?_,ChainRule.fold_W hf x z N⟩
  intro i hi v hv
  have h := hC i v N (le_sup_of_le (mem_range.mpr (Nat.lt_succ_of_le hi))
    (le_sup (mem_range.mpr (Nat.lt_succ_of_le hv))))
  rw [he,ChainRule.subst_q] at h
  exact h

end
end UnitDistance.Ihara.Eight
