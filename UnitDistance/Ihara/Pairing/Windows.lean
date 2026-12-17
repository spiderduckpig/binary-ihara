module

public import UnitDistance.Ihara.Pairing.Basic

@[expose] public section

/-!
# Finite windows of Laurent coefficients

Each shift by a single exponent changes the index by the number of
coordinates. Additivity gives the same rule for every commensurable
lattice. In any system of tuple coordinates a deep enough cut is integral.
-/

namespace UnitDistance.Ihara.Pairing
open _root_.Ihara _root_.Ihara.Ram _root_.Ihara.Index LaurentSeries HahnSeries Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {k ι : Type} [Field k]

/-- Forget all but the constant scalar action. -/
def onConstants (f : (ι → k⸨X⸩) →ₗ[k⸨X⸩] (ι → k⸨X⸩)) :
    (ι → k⸨X⸩) →ₗ[k] (ι → k⸨X⸩) where
  toFun := f
  map_add' := f.map_add
  map_smul' c z := by rw [smul_constants, map_smul, ← smul_constants]; rfl

def shift (k ι : Type) [Field k] (p : ℕ) :
    (ι → k⸨X⸩) →ₗ[k] (ι → k⸨X⸩) :=
  onConstants ((single (p : ℤ) (1 : k)) • LinearMap.id)

theorem shift_apply (p : ℕ) (z : ι → k⸨X⸩) :
    shift k ι p z = (single (p : ℤ) (1 : k)) • z := rfl

theorem shift_onto (p : ℕ) : Function.Surjective (shift k ι p) := by
  intro z
  refine ⟨(single (p : ℤ) (1 : k))⁻¹ • z, ?_⟩
  rw [shift_apply, smul_inv_smul₀ (single_ne_zero one_ne_zero)]

theorem shift_preimage (p : ℕ) :
    (standard k ι).comap (shift k ι p) = cut k ι (-↑p) := by
  ext z
  rw [Submodule.mem_comap, mem_standard, shift_apply, mem_cut]
  apply forall_congr'
  intro i
  change 0 ≤ (single (p : ℤ) (1 : k) * z i).order ↔ _
  by_cases h : z i = 0
  · simp [h]
  rw [order_mul (single_ne_zero one_ne_zero) h, order_single one_ne_zero, or_iff_right h]
  omega

variable [Fintype ι]

theorem step (n : ℤ) : Jump (cut k ι (n+1)) (cut k ι n) (Fintype.card ι) := by
  let f : (cut k ι n) →ₗ[k] (ι → k) :=
    { toFun := fun z i => (z.val i).coeff n
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply Jump.realize (cut_anti (by omega)) f _ _ (finrank_pi k)
  · intro v
    refine ⟨⟨fun i => single n (v i), fun i j hj => coeff_single_of_ne hj.ne⟩, ?_⟩
    exact funext fun i => coeff_single_same n (v i)
  · intro z
    constructor
    · intro hz i j hj
      rcases lt_or_eq_of_le (show j ≤ n by omega) with hl|rfl
      · exact z.property i j hl
      exact congrFun hz i
    · intro hz
      exact funext fun i => hz i n (by omega)

theorem window (n : ℤ) (m : ℕ) :
    Jump (cut k ι (n + m)) (cut k ι n) (Fintype.card ι * m) := by
  induction m with
  | zero => simpa using Jump.refl (cut k ι n)
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc, Nat.mul_succ, add_comm (_ * m)]
    exact (step _).trans ih

theorem deep (m : ℕ) :
    Jump (cut k ι m) (standard k ι) (Fintype.card ι * m) := by
  simpa [standard] using (window (k := k) (ι := ι) 0 m)

theorem poles (m : ℕ) :
    Jump (standard k ι) (cut k ι (-↑m)) (Fintype.card ι * m) := by
  simpa [standard] using (window (k := k) (ι := ι) (-↑m) m)

theorem shift_index {U : Submodule k (ι → k⸨X⸩)} {a : ℤ}
    (h : Rel U (standard k ι) a) (p : ℕ) :
    Rel U (U.comap (shift k ι p)) ↑(Fintype.card ι * p) := by
  have g := h.comap _ (shift_onto p)
  rw [shift_preimage] at g
  have e := (h.trans (poles p).rel).trans g.symm
  rwa [add_comm a, add_neg_cancel_right] at e

section
variable {E G T : Type} [Field E] [Algebra k⸨X⸩ E]
    [FiniteDimensional k⸨X⸩ E] [IsGalois k⸨X⸩ E] [Group G]
    [MulAction G T] [Finite T]
    (r : Gal(E/k⸨X⸩) →* G)
    (A : (ι → k⸨X⸩) ≃ₗ[k⸨X⸩] Tuples.space r T)

theorem cut_le_lattice : ∃ n : ℕ, cut k ι n ≤ lattice r A := by
  classical
  let e : ι → ι → k⸨X⸩ := fun i => Pi.single i 1
  let b (p : ι × T) := -(order k E).v ((A (e p.1)).val p.2)
  obtain ⟨m,hm⟩ := (Set.finite_range b).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt m
  refine ⟨n, ?_⟩
  intro z hz t
  let L : (ι → k⸨X⸩) →ₗ[k⸨X⸩] E :=
    { toFun := fun z => (A z).val t
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }
  have he : z = ∑ i, z i • e i := by
    funext j
    simp [Finset.sum_apply, e, Pi.single_apply]
  change (order k E).AtLeast 0 (L z)
  rw [he, map_sum]
  apply OrderFn.AtLeast.sum
  intro i _
  change (order k E).AtLeast 0 ((A (z i • e i)).val t)
  rw [slot_smul]
  have hc : (order k E).AtLeast n (algebraMap k⸨X⸩ E (z i)) := by
    rcases (mem_cut z n).mp hz i with h|h
    · rw [h, map_zero]
      exact (order k E).zero_bound _
    exact Or.inr (by rw [order_base]; exact_mod_cast h)
  apply (hc.mul ((order k E).exact_bound _)).mono
  have hmt := (hm (Set.mem_range_self (f := b) (i,t))).trans hn.le
  change -(order k E).v ((A (e i)).val t) ≤ (n : ℚ) at hmt
  linarith

end

end
end UnitDistance.Ihara.Pairing
