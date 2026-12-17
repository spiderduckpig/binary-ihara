module

public import UnitDistance.Ihara.Eight.ShiftRank

@[expose] public section

/-!
# Spans of shifted independent rows

For a fixed number of periods it suffices to check the specialization
and the containing space on individual rows. Right clock correction
makes the shift commute with arbitrary left coefficients.
-/
namespace UnitDistance.Ihara.Eight
open Three (Flag RowStable row_stable)
open Ranks
set_option autoImplicit false
noncomputable section

variable {K B I κ : Type} [Field K] [Ring B] [Algebra K B]
    {F : Flag K B} {R : Submodule K (κ → B)}
    {u : Module.End B (ℕ → B)} {b : I → ℕ → B} {s q L : ℕ} {t : ℚ}

def shiftRows (K : Type) [Field K] [Algebra K B] (u : Module.End B (ℕ → B))
    (b : I → ℕ → B) (s : ℕ) : Submodule K (ℕ → B) :=
  ⨆ i, ⨆ p : Fin s, row K ((u ^ p.val) (b i))

theorem shiftRows_mono (h : q ≤ s) : shiftRows K u b q ≤ shiftRows K u b s := by
  refine iSup_le fun i => iSup_le fun p => ?_
  exact le_iSup_of_le i <| le_iSup_of_le (⟨p.val,p.isLt.trans_le h⟩ : Fin s) le_rfl

theorem mem_shiftRows (i : I) (h : q < s) : (u ^ q) (b i) ∈ shiftRows K u b s := by
  refine Submodule.mem_iSup_of_mem i <| Submodule.mem_iSup_of_mem (⟨q,h⟩ : Fin s) ?_
  simpa only [one_mul] using mem_row (k:=K) (r:=(u ^ q) (b i)) 1

theorem shiftRows_stable (K : Type) [Field K] [Algebra K B] (u : Module.End B (ℕ → B))
    (b : I → ℕ → B) (s : ℕ) : RowStable (shiftRows K u b s) :=
  RowStable.iSup fun _ => RowStable.iSup fun _ => row_stable K _

private theorem shiftRows_map {Y : Submodule K (κ → B)}
    (f : (ℕ → B) →ₗ[B] (κ → B)) (hy : RowStable Y)
    (h : ∀ i p, p < s → f ((u ^ p) (b i)) ∈ Y) :
    ∀ z ∈ shiftRows K u b s, f z ∈ Y := by
  have he : shiftRows K u b s ≤ Y.comap (f.restrictScalars K) := by
    refine iSup_le fun i => iSup_le fun p => ?_
    rintro _ ⟨a,rfl⟩
    change f (a • (u ^ p.val) (b i)) ∈ Y
    rw [map_smul]
    exact hy _ _ (h i p p.isLt)
  exact fun _ hz => he hz

theorem shiftRows_sub (z : ℕ → B) (hz : z ∈ shiftRows K u b s) :
    u z - z ∈ shiftRows K u b (s+1) := by
  refine Submodule.sub_mem _ (shiftRows_map u (shiftRows_stable K u b _) ?_ z hz)
    (shiftRows_mono (Nat.le_succ _) hz)
  intro i p hp
  rw [← Module.End.mul_apply,← pow_succ']
  exact mem_shiftRows i (Nat.succ_lt_succ hp)

theorem shiftRows_cancel (ℓ : (ℕ → B) →ₗ[B] (κ → B)) (c : I → κ → B)
    (h : ∀ i p, p ≤ s → ℓ ((u ^ p) (b i)) = c i) (z : ℕ → B)
    (hz : z ∈ shiftRows K u b s) : ℓ (u z - z) = 0 := by
  have hbot : RowStable (⊥ : Submodule K (κ → B)) := by
    intro a v hv
    rw [Submodule.mem_bot] at hv
    rw [hv,smul_zero]
    exact Submodule.zero_mem _
  refine (Submodule.mem_bot K).mp (shiftRows_map (ℓ.comp (u - LinearMap.id)) hbot ?_ z hz)
  intro i p hp
  change ℓ (u ((u ^ p) (b i)) - (u ^ p) (b i)) ∈ (⊥ : Submodule K (κ → B))
  rw [map_sub,← Module.End.mul_apply,← pow_succ',h i _ hp,h i _ hp.le,sub_self]
  exact Submodule.zero_mem _

/-- A separate specialization for each finite window suffices. The target
space Y may contain additional rows outside that window. -/
theorem cost_shifted_rows [Finite I] [FiniteDimensional K B]
    {Y : Submodule K (ℕ → B)} [FiniteDimensional K Y]
    (hf : Filtered F) (ht : 0 < t) (ht' : t < 1)
    (r : ℕ) (x : Fin 8 → B) (b : I → ℕ → B) (c : I → κ → B)
    (ℓ : (ℕ → B) →ₗ[B] (κ → B)) (hℓ : ∀ n, ∀ z ∈ W F n, ℓ z ∈ W F n)
    (hr : R ≤ ⨆ i, row K (c i)) (hy : RowStable Y)
    (hrow : ∀ i p, p < s → (U r x ^ p) (b i) ∈ Y)
    (hspec : ∀ i p, p ≤ s → ℓ ((U r x ^ p) (b i)) = c i) :
    (s : ℚ) * cost F R t L ≤ cost F Y t L := by
  let V := shiftRows K (U r x) b
  haveI : ∀ j, FiniteDimensional K (V j) := by
    intro j
    unfold V shiftRows row
    infer_instance
  have hcover : R ≤ (V 1).map (ℓ.restrictScalars K) := by
    refine hr.trans (iSup_le fun i => ?_)
    rintro _ ⟨a,rfl⟩
    refine ⟨a • (U r x ^ 0) (b i),shiftRows_stable K _ _ _ a _ (mem_shiftRows i (by decide)),?_⟩
    change ℓ (a • (U r x ^ 0) (b i)) = a • c i
    rw [map_smul,hspec i 0 (Nat.zero_le _)]
  have hle : V s ≤ Y := iSup_le fun i => iSup_le fun p => hy.row_le (hrow i p p.isLt)
  refine le_trans (U_shift_cost (V:=V) (s:=s) hf ht ht' r x ℓ hℓ hcover
    (fun _ _ => shiftRows_mono (by omega)) (fun _ _ => shiftRows_sub) ?_)
    (cost_le_of_le ht ht' hle)
  intro p hp
  exact shiftRows_cancel ℓ c (fun i j hj => hspec i j (hj.trans hp.le))

end
end UnitDistance.Ihara.Eight
