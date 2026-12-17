module

public import UnitDistance.Ihara.Ranks.HighColumns
public import UnitDistance.Ihara.Three.Reverse
public import UnitDistance.Ihara.Three.Labels

@[expose] public section

/-!
# Derivative rows of reversed Taylor equations

Reversal turns one orbit period into conjugation by the clock on the
left and its inverse on the right. At a solution only the left factor
survives in the last-letter derivative. Cyclic reduction then gives the
same row space at precision N as the finite column family at precision L.
The cut stays fixed throughout the comparison.
-/

namespace UnitDistance.Ihara.Three
open UnitDistance.BinaryTower.Presentation (Free X eval level down)
open UnitDistance.BinaryTower.Presentation.Cycling (equation clock)
open Ranks (Filtered row D raw row_factor turn_free D_mul D_product
  adapt_free clock_period map_D)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {B : Type} [Ring B] [Algebra (ZMod 2) B] {K : Type} [Field K] [Algebra K B]
    {F : ℕ → Submodule K B} {d L r j m N : ℕ} {C : High.Cut} {x : Fin (d+2) → B}

/-- At a solution, reversing a conjugated equation leaves only the
clock on the left of its derivative. This does not require a period bound. -/
theorem D_rev_clock {p : Free (Fin (d+2))} (hp : p ∈ level X 1)
    (h0 : eval x (rev p) = 0) (n : ℕ) (i : Fin (d+2)) :
    D x (rev (clock X ^ n * p * clock X)) i = clock x * D x (rev p) i := by
  have hc : rev (clock (X : Fin (d+2) → Free _)) = clock X := by simp [clock]
  have hu : eval (0 : Fin (d+2) → ZMod 2) (clock X ^ n) = 1 := by simp [clock]
  have hu' : eval x (clock X) = clock x := by simp [clock]
  rw [rev_mul,rev_mul,rev_pow,hc,← mul_assoc,D_mul,map_mul,h0,mul_zero,zero_mul,
    zero_add,hu,one_smul,D_product _ _ (rev_level hp),hu']

/-- A whole period in the reversed presentation acts by the clock on the left. -/
theorem translate_turn (hf : Filtered F) (hl : F L = ⊥)
    (hx : ∀ i, x i ∈ F 1) (hr : L < 2^r)
    (h0 : ∀ p ∈ constraints d C L (2^r), eval x p = 0)
    (ha : High.label C L j m) (s : ℕ) (i : Fin (d+2)) :
    translate d L r x (s+(d+1)) j m i =
      clock x * translate d L r x s j m i := by
  have he := h0 (rev (equation d X (2^r) L s j m))
    ⟨_,.inr ⟨s,j,m,ha,rfl⟩,rfl⟩
  have hp := down X ((show 1 ≤ 3 by decide).trans (High.at_least_three ha))
    (High.equation_mem d r s ha)
  have ht := rev_level (turn_free d hr s j m)
  rw [rev_sub] at ht
  rw [translate,translate,hf.D_eq hl hx ht,D_rev_clock hp he]

theorem translate_shift (hf : Filtered F) (hl : F L = ⊥)
    (hx : ∀ i, x i ∈ F 1) (hr : L < 2^r)
    (h0 : ∀ p ∈ constraints d C L (2^r), eval x p = 0)
    (ha : High.label C L j m) (s a : ℕ) (i : Fin (d+2)) :
    translate d L r x (s+a*(d+1)) j m i =
      clock x ^ a * translate d L r x s j m i := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,translate_turn hf hl hx hr h0 ha,ih,pow_succ',mul_assoc]

theorem translate_mod (hf : Filtered F) (hl : F L = ⊥)
    (hx : ∀ i, x i ∈ F 1) (hr : L < 2^r)
    (h0 : ∀ p ∈ constraints d C L (2^r), eval x p = 0)
    (ha : High.label C L j m) (s : ℕ) (i : Fin (d+2)) :
    translate d L r x s j m i =
      clock x ^ (s/(d+1)) * translate d L r x (s%(d+1)) j m i := by
  have h := translate_shift hf hl hx hr h0 ha (s%(d+1)) (s/(d+1)) i
  rw [Nat.mul_comm (s/(d+1)),Nat.mod_add_div] at h
  exact h

theorem row_shift_eq (hf : Filtered F) (hn : F N = ⊥) (hx : ∀ i, x i ∈ F 1)
    (hr : N < 2^r) (h0 : ∀ p ∈ constraints d C N (2^r), eval x p = 0)
    (ha : High.label C N j m) (s a : ℕ) :
    row K (translate d N r x (s+a*(d+1)) j m) =
      row K (translate d N r x s j m) := by
  have hu := clock_period hf hn hx hr
  refine le_antisymm (row_factor (translate_shift hf hn hx hr h0 ha s a))
    (row_factor (a:=clock x ^ ((2^r-1)*a)) ?_)
  intro i
  rw [translate_shift hf hn hx hr h0 ha,← mul_assoc,← pow_add,← Nat.succ_mul,
    show (2^r-1 : ℕ).succ = 2^r by omega,pow_mul,hu,one_pow,one_mul]

theorem translate_adapt (hf : Filtered F) (hn : F N = ⊥) (hx : ∀ i, x i ∈ F 1)
    (hL : N ≤ L) (ha : High.label C L j m) (s r : ℕ) :
    translate d L r x s j m = translate d N r x (L-N+s) j m := by
  have h := rev_level (adapt_free d (2^r) hL (High.label_pos ha) s j)
  rw [rev_sub] at h
  exact hf.D_eq hn hx h

/-- Compare arbitrary translates at precision N to a finite list at precision L.
A high label missing at the lower precision contributes a zero derivative. -/
theorem raw_columns (hf : Filtered F) (hn : F N = ⊥) (hx : ∀ i, x i ∈ F 1)
    (hL : N ≤ L) (hr : L < 2^r) (h0 : ∀ p ∈ constraints d C N (2^r), eval x p = 0)
    (hlabels : ∀ j m, High.label C L j m ↔ j < L+2 ∧ m = num j) :
    raw K x (constraints d C N (2^r)) = ⨆ c : Slot d L, row K (column d L r x c) := by
  apply le_antisymm
  · refine iSup_le fun p => iSup_le fun hp => ?_
    obtain ⟨q,hq,rfl⟩ := hp
    rcases hq with h | ⟨s,j,m,ha,rfl⟩
    · rw [hf.D_zero hn hx (rev_level h)]
      exact bot_le
    have hb := High.label_mono hL ha
    obtain ⟨hj,rfl⟩ := (hlabels j m).mp hb
    let w := s + L*(d+1) - (L-N)
    have hw : L-N+w = s + L*(d+1) := by
      have hh : L ≤ L * (d+1) := Nat.le_mul_of_pos_right L (Nat.succ_pos d)
      unfold w
      omega
    refine le_iSup_of_le
      ((⟨w%(d+1),Nat.mod_lt _ (Nat.succ_pos _)⟩,⟨j,hj⟩) : Slot d L) ?_
    change row K (translate d N r x s j (num j)) ≤
      row K (translate d L r x (w%(d+1)) j (num j))
    have he := row_shift_eq hf hn hx (hL.trans_lt hr) h0 ha (L-N+w%(d+1)) (w/(d+1))
    rw [Nat.add_assoc,Nat.mul_comm (w/(d+1)),Nat.mod_add_div,hw] at he
    rw [translate_adapt hf hn hx hL hb,← he,row_shift_eq hf hn hx (hL.trans_lt hr) h0 ha]
  · refine iSup_le ?_
    rintro ⟨s,⟨j,hj⟩⟩
    have ha := (hlabels j (num j)).mpr ⟨hj,rfl⟩
    change row K (translate d L r x s.val j (num j)) ≤ _
    by_cases hb : High.label C N j (num j)
    · rw [translate_adapt hf hn hx hL ha]
      exact le_iSup_of_le (rev (equation d X (2^r) N (L-N+s.val) j (num j)))
        (le_iSup_of_le (show _ ∈ constraints d C N (2^r) from
          ⟨_,.inr ⟨L-N+s.val,j,num j,hb,rfl⟩,rfl⟩) le_rfl)
    have h := down X (High.deep_label ha hb) (High.equation_mem d r s.val ha)
    rw [translate,hf.D_zero hn hx (rev_level h)]
    exact bot_le

/-- The low-precision derivative space in B is exactly the span of the
images of the reversed high-precision columns in A. -/
theorem image_rows {A : Type} [Ring A] [Algebra (ZMod 2) A] [Algebra K A]
    (ρ : A →ₐ[K] B) {z : Fin (d+2) → A} (hz : ∀ i, ρ (z i) = x i)
    (hf : Filtered F) (hn : F N = ⊥) (hx : ∀ i, x i ∈ F 1)
    (hL : N ≤ L) (hr : L < 2^r) (h0 : ∀ p ∈ constraints d (near L) N (2^r), eval x p = 0)
    (hN : 12 ≤ N) :
    (⨆ p ∈ constraints d (near L) N (2^r), row K (D x p)) =
      ⨆ c : Slot d L, row K (ρ ∘ column d L r z c) := by
  have hlabels (j m : ℕ) : High.label (near L) L j m ↔ j < L+2 ∧ m = num j :=
    labels (by omega)
  refine (raw_columns hf hn hx hL hr h0 hlabels).trans ?_
  apply iSup_congr
  intro c
  have he : ρ.toRingHom ∘ z = x := funext hz
  apply congrArg (row K)
  rw [column,translate,← he,map_D]
  rfl

end
end UnitDistance.Ihara.Three
