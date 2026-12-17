module

public import UnitDistance.Ihara.Eight.Recurrence
public import UnitDistance.Ihara.Eight.Discount
public import UnitDistance.Ihara.Eight.Double
public import UnitDistance.Ihara.Eight.Increment
public import UnitDistance.Ihara.Eight.Masks
public import UnitDistance.Ihara.Eight.Prices.Delay

@[expose] public section

/-!
# Companion cost from the delayed products

The last temporary prefix gives one extra delay. Every side generator
is permanent, so a single family of kernel witnesses suffices for all
the intermediate chains. At the terminal companion a second letter
contributes to the first delay and the first letter is permanent.
-/

namespace UnitDistance.Ihara.Eight.Recurrence
open Three Ranks
set_option autoImplicit false

variable {K B ι : Type} [Field K] [Ring B] [Algebra K B]
    {F : Flag K B} {R : Submodule K (ι → B)} {b : ι → B}
    [FiniteDimensional K B] [FiniteDimensional K R]
    {x : Fin 8 → B} {L : ℕ} {t : ℚ}

/-- For each temporary delay the corresponding prefix is long enough. -/
theorem stage_delay {q k : ℕ} (hq : q < Prices.steps k) :
    let s := Prices.stage k (q+1)
    1 ≤ s ∧ s ≤ k ∧ q+1 ≤ (if s = k then s+1 else s) := by
  rw [Prices.stage_eq hq]
  have hk : k ≠ 0 := by
    intro he
    simp [Prices.steps, he] at hq
  rw [Prices.steps, ite_eq_right hk] at hq
  dsimp
  split <;> omega

/-- The prescribed finite delays and the permanent prefix and side
products imply the full companion bound on the cost increase. -/
theorem companion_pos (hf : Filtered F) (hm : F L = ⊥) (ht : 0 < t) (ht' : t < 1)
    (hr : RowStable R) (d k : ℕ) (hd : 0 < d + Prices.bonus k)
    (hb : b ∈ R ⊔ Ranks.W F (d + Prices.bonus k - 1))
    (h : ∀ i, ∃ T : Delays.Frame F, Adapted T (seq x i 0) (seq x i 1)
      (seq x i 6) (seq x i 5) (seq x i 4))
    (n : ℕ)
    (hP : ∀ q, 1 ≤ q → q ≤ k →
      Admits F R b (d + Prices.bonus k) (if q=k then q+1 else q) q (initialP (seq x n) q))
    (hK : Admits F R b (d + Prices.bonus k) L (k+1) (initialP (seq x n) (k+1)))
    (hZ : ∀ v, v < k → ∀ m ≤ min v 3,
      Admits F R b (d + Prices.bonus k) L (v+m+3) (initial (seq x n) v m))
    (hk : 0 < k) :
    inc F R b t L ≤ t^d * Prices.u t k * hilbert F t L := by
  let D := d + Prices.bonus k
  have hz := Masks.first_degree h n
  have lower {u s : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k+1)
      (hp : Admits F R b D u s (initialP (seq x n) s)) :
      (1 - Prices.η t s) * hilbert F t L ≤ sz F t L (Delay F R b D u) := by
    have he := Eight.recurrence hf ht hz (single_bound hf hm ht h n)
      (side_bound hf hm ht h n) hs
    refine he.trans (sz_mono F L ht.le (discount hf (delay_valid hf)
      (delay_left hf hr hd) (seq x n) hz hs (mem_delay.mpr hp) ?_))
    intro v hv m hmv
    exact delay_permanent hf hm hd _ (mem_delay.mpr (hZ v (by omega) m hmv))
  refine (inc_tail hf hm ht ht' hr hd hb (Prices.steps k)).trans
    (Prices.companion_le (A := fun q => sz F t L (Delay F R b D q))
      ht ht' hk ?_ (lower (by omega) le_rfl hK))
  intro q hq
  obtain ⟨hs,hsk,hq'⟩ := stage_delay hq
  exact lower hs (hsk.trans (Nat.le_succ k))
    (mem_delay.mp (delay_anti hf hq' _ (mem_delay.mpr (hP _ hs hsk))))

/-- At the terminal companion both letters occur at the first delay.
The first letter comes from the permanent prefix of length one. -/
theorem companion_zero (hf : Filtered F) (hm : F L = ⊥) (ht : 0 < t) (ht' : t < 1)
    (hr : RowStable R) (d : ℕ)
    (hb : b ∈ R ⊔ Ranks.W F (d+1-1))
    (h : ∀ i, ∃ T : Delays.Frame F, Adapted T (seq x i 0) (seq x i 1)
      (seq x i 6) (seq x i 5) (seq x i 4))
    (n : ℕ)
    (hK : Admits F R b (d+1) L 1 (initialP (seq x n) 1))
    (h3 : ∀ i, ∃ T : Delays.Frame F, Three.Symbols.Adapted T
      (seq x i 0) (seq x i 1) (seq x i 2))
    (hB : Admits F R b (d+1) 1 1 (seq x n 1)) :
    inc F R b t L ≤ t^d * Prices.u t 0 * hilbert F t L := by
  have hd : 0 < d+1 := Nat.succ_pos d
  have letter {u : ℕ} {a : B} (ha : Admits F R b (d+1) u 1 a) :
      ideal F 1 a ≤ Delay F R b (d+1) u :=
    right_le (delay_valid hf) (fun _ _ hy => delay_left hf hr hd hy (mem_delay.mpr ha))
  have hA : ideal F 1 (seq x n 0) ≤ Delay F R b (d+1) L := by
    apply letter
    simpa only [initialP, mul_one] using hK
  have hAB := sup_le (hA.trans (delay_permanent hf hm hd)) (letter hB)
  exact (inc_tail hf hm ht ht' hr hd hb 1).trans
    (Prices.companion_zero_le (A := fun q => sz F t L (Delay F R b (d+1) q)) ht ht'
      ((double_bound hf hm ht h3 n).trans (sz_mono F L ht.le hAB))
      ((single_bound hf hm ht h n 0).trans (sz_mono F L ht.le hA)))

/-- At k = 0 the one temporary coefficient is the second letter.
For k positive only the delayed prefixes and their side kernels are used. -/
theorem companion (hf : Filtered F) (hm : F L = ⊥) (ht : 0 < t) (ht' : t < 1)
    (hr : RowStable R) (d k : ℕ) (hd : 0 < d + Prices.bonus k)
    (hb : b ∈ R ⊔ Ranks.W F (d + Prices.bonus k - 1))
    (h : ∀ i, ∃ T : Delays.Frame F, Adapted T (seq x i 0) (seq x i 1)
      (seq x i 6) (seq x i 5) (seq x i 4))
    (n : ℕ)
    (hP : ∀ q, 1 ≤ q → q ≤ k →
      Admits F R b (d + Prices.bonus k) (if q=k then q+1 else q) q (initialP (seq x n) q))
    (hK : Admits F R b (d + Prices.bonus k) L (k+1) (initialP (seq x n) (k+1)))
    (hZ : ∀ v, v < k → ∀ m ≤ min v 3,
      Admits F R b (d + Prices.bonus k) L (v+m+3) (initial (seq x n) v m))
    (h3 : ∀ i, ∃ T : Delays.Frame F, Three.Symbols.Adapted T (seq x i 0) (seq x i 1) (seq x i 2))
    (hB : k = 0 → Admits F R b (d+Prices.bonus k) 1 1 (seq x n 1)) :
    inc F R b t L ≤ t^d * Prices.u t k * hilbert F t L := by
  by_cases hk : k = 0
  · subst k
    exact companion_zero hf hm ht ht' hr d hb h n hK h3 (hB rfl)
  exact companion_pos hf hm ht ht' hr d k hd hb h n hP hK hZ (Nat.pos_of_ne_zero hk)

end UnitDistance.Ihara.Eight.Recurrence
