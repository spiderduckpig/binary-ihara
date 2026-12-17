module

public import UnitDistance.Ihara.Three.Visibility.Rows
public import UnitDistance.Ihara.Three.Visibility.Mass

@[expose] public section

/-!
# Visibility at a single cutoff

A layer of degree d is invisible at n < d by the row degree assumption.
In the next Q cutoffs its dimension gain is bounded by the codimension
of the corrections at depth n+1-d. At later cutoffs the entire graded
layer is charged.
-/

namespace UnitDistance.Ihara.Three.Visibility
open Ranks Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {k B ι I : Type} [Field k] [Ring B] [Algebra k B] [Fintype I]
    [FiniteDimensional k B] [Fintype ι] {F : Flag k B} {m : ℕ}

def width (F U : Flag k B) (s : ℕ) : ℚ := dim (U s) - dim (F (s+1))

def bill (F : Flag k B) (a : I → ℕ) (U : I → ℕ → Flag k B) (Q : ℕ)
    (c : I × Fin m) : ℕ → ℚ :=
  charge (a c.1 + c.2.val) Q (width F F c.2.val)
    (fun q => width F (U c.1 (q+1)) c.2.val)

theorem increment (hf : Filtered F) (hm : F m = ⊥)
    (tag a : I → ℕ) (b : I → ι → B) (ha : ∀ i, 0 < a i)
    (hb : ∀ i h, b i h ∈ F (a i-1))
    (Q : ℕ) {U : I → ℕ → Flag k B}
    (hu : ∀ i q, q < Q → U i (q+1) ≤ Stock F tag a b i (q+1)) (n : ℕ) (c : I × Fin m) :
    seen F (prior (before tag a) (layer F b) c ⊔ layer F b c) n -
      seen F (prior (before tag a) (layer F b) c) n ≤ bill F a U Q c n := by
  rw [seen_eq, seen_eq, ← sup_assoc, sub_sub_sub_cancel_right]
  change dim (lower F tag a b n c ⊔ (F c.2.val).map (multiply k (b c.1))) -
    dim (lower F tag a b n c) ≤ _
  rw [new_dim, bill, charge]
  by_cases h : a c.1 + c.2.val ≤ n
  · rw [ite_eq_left h]
    split
    · rename_i hw
      have hh := dim_mono ((hu c.1 (n-(a c.1 + c.2.val)) (by omega) c.2.val).trans
        (hidden tag a b hf hm n c (q:=n-(a c.1 + c.2.val)+1) (by omega)))
      unfold width
      linarith only [hh]
    · unfold width
      apply sub_le_sub_left
      apply dim_mono
      refine le_inf (hf.anti (Nat.le_succ _)) ?_
      intro z hz
      exact mem_lower tag a b hf hm n c c.1 hz (by omega)
  · rw [ite_eq_right h]
    apply sub_nonpos.mpr
    apply dim_mono
    refine le_inf le_rfl ?_
    intro z hz
    apply Submodule.mem_sup_left
    apply Ranks.mem_W.mpr
    intro j
    have := ha c.1
    exact hf.anti (show n ≤ c.2.val + (a c.1-1) by omega) (hf.mul hz (hb c.1 j))

theorem at_cutoff (hf : Filtered F) (hm : F m = ⊥)
    (tag a : I → ℕ) (b : I → ι → B) (ha : ∀ i, 0 < a i)
    (hb : ∀ i h, b i h ∈ F (a i-1))
    (Q : ℕ) {U : I → ℕ → Flag k B}
    (hu : ∀ i q, q < Q → U i (q+1) ≤ Stock F tag a b i (q+1)) (n : ℕ) :
    seen F (⨆ i, row k (b i)) n ≤ ∑ c : I × Fin m, bill F a U Q c n := by
  apply (seen_mono (spans b hf hm) n).trans
  exact seen_layers F n (before tag a) (order tag a m) (layer F b)
    (fun c => bill F a U Q c n) (increment hf hm tag a b ha hb Q hu n)

end
end UnitDistance.Ihara.Three.Visibility
