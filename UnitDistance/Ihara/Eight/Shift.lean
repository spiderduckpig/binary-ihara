module

public import UnitDistance.Ihara.Eight.Rows

@[expose] public section

/-!
# Shift by one residue period

The inverse clock acts on the right so that the shift is linear over
the entire coefficient ring on the left. Modulo each filtration step,
a sequence fixed by the shift vanishes by induction on its index.
-/

namespace UnitDistance.Ihara.Eight
open Three (Flag)
open Ranks
open UnitDistance.BinaryTower.Presentation.Cycling (clock)
set_option autoImplicit false
noncomputable section

variable {K B : Type} [Field K] [Ring B] [Algebra K B] {F : Flag K B}
    {n : ℕ} {b : ℕ → B}

/-- Shift the independent columns and remove the clock on the right. -/
def U (r : ℕ) (x : Fin 8 → B) : Module.End B (ℕ → B) where
  toFun b j := if 7 ≤ j then b (j-7) * clock x ^ (2^r-1) else 0
  map_add' b c := by
    funext j
    by_cases h : 7 ≤ j <;> simp [h,add_mul]
  map_smul' a b := by
    funext j
    by_cases h : 7 ≤ j <;> simp [h,mul_assoc]

theorem U_apply (r : ℕ) (x : Fin 8 → B) (b : ℕ → B) (j : ℕ) :
    U r x b j = if 7 ≤ j then b (j-7) * clock x ^ (2^r-1) else 0 := rfl

private theorem U_mem (hf : Filtered F) (r : ℕ) (x : Fin 8 → B) (j : ℕ)
    (hb : ∀ i < j, b i ∈ F n) : U r x b j ∈ F n := by
  rw [U_apply]
  split
  · exact hf.mul (hb (j-7) (by omega)) (show clock x ^ (2^r-1) ∈ F 0 by rw [hf.whole]; trivial)
  · exact (F n).zero_mem

theorem U_W (hf : Filtered F) (r : ℕ) (x : Fin 8 → B) (hb : b ∈ Ranks.W F n) :
    U r x b ∈ Ranks.W F n :=
  mem_W.mpr fun j => U_mem hf r x j fun i _ => mem_W.mp hb i

theorem U_pow_W (hf : Filtered F) (r : ℕ) (x : Fin 8 → B) (hb : b ∈ Ranks.W F n) (p : ℕ) :
    (U r x ^ p) b ∈ Ranks.W F n := by
  induction p with
  | zero => simpa using hb
  | succ p ih =>
    rw [pow_succ',Module.End.mul_apply]
    exact U_W hf r x ih

theorem U_sub_mem (hf : Filtered F) (r : ℕ) (x : Fin 8 → B) :
    U r x b - b ∈ Ranks.W F n ↔ b ∈ Ranks.W F n := by
  constructor
  · intro h
    refine mem_W.mpr fun j => ?_
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have hh := (F n).sub_mem (U_mem hf r x j ih) (mem_W.mp h j)
      rwa [Pi.sub_apply,sub_sub_cancel] at hh
  · exact fun hb => (Ranks.W F n).sub_mem (U_W hf r x hb) hb

end
end UnitDistance.Ihara.Eight
