module

public import UnitDistance.Ihara.Higher.Supply

@[expose] public section

/-!
# Split places and large auxiliary cyclic quotients

The split places contribute no required gain. At each auxiliary site
the norm relation vanishes in the global representation, so the local
contribution offsets exactly one term of the restriction loss.
-/
namespace UnitDistance.Ihara.Higher
open Module
open _root_.Ihara
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 600000

namespace Marked

variable {k Γ S J : Type} [Field k] [Group Γ] [TopologicalSpace Γ]
    {n : ℕ} {P : S ⊕ Fin n ⊕ J → Type} [∀ i, Group (P i)]
    (T : Places Γ P) (M : ∀ i : S, Model k (P (.inl i)))

def assemble (M : ∀ i : S, Model k (P (.inl i))) :
    ∀ i, Model k (P i)
  | .inl i => M i
  | .inr i => Model.full k (P (.inr i))

def rates (gain : S → ℚ) (t : ℚ) : S ⊕ Fin n ⊕ J → ℚ
  | .inl i => gain i
  | .inr (.inl _) => 0
  | .inr (.inr _) => t

variable [Fintype S] [Fintype J] [ContinuousMul Γ] [Algebra (ZMod 2) k] [CharP k 2]

theorem balance (gain : S → ℚ) {t : ℚ}
    (hs : 1 + (Fintype.card S + (n-1) : ℕ) * t ≤ ∑ i, gain i) :
    1 + ((Fintype.card S + (n-1) + Fintype.card J : ℕ) : ℚ) * t ≤
      ∑ i : S ⊕ Fin n ⊕ J, rates gain t i := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [rates,Finset.sum_const_zero,zero_add,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Nat.cast_add]
  push_cast at hs ⊢
  linarith only [hs]

theorem cover [∀ i, Finite (P i)] [CompactSpace Γ] [∀ i, CompactSpace (T.H i)]
    {N m r : ℕ} (hn : N ≤ m) (hr : N < 2^r)
    (hc : ∀ i : J, IsCyclic (P (.inr (.inr i))))
    (hcard : ∀ i : J, Nat.card (P (.inr (.inr i))) = 2^r)
    (h : Loss (Fintype.card S + (n-1) + Fintype.card J)
      (resScalar (ZMod 2) T.r T.continuous)) (h₂ : ScalarH2 (ZMod 2) Γ)
    {t : ℚ} (ht : 0 < t) (ht' : t < 1)
    (gain : S → ℚ) (hs : 1 + (Fintype.card S + (n-1) : ℕ) * t ≤ ∑ i, gain i)
    (hw : ∀ i, Supplies (M i) N m t (gain i)) :
    ∃ C : Cover T 2, N < Nat.card C.G := by
  let : ∀ i, Fintype (P i) := fun i => Fintype.ofFinite _
  apply past
  intro C hC
  have hm := hC.trans hn
  refine Envelope.grow C (assemble (P:=P) M) (Index.loss k h) (Index.scalarH2 k h₂)
    ht ht' hm (rates gain t) (balance (n:=n) gain hs) ?_
  rintro (i | (i | i))
  · exact Envelope.amount_ge C _ (i:=.inl i) (hw i) hC hm
  · rw [rates,zero_mul]
    exact Envelope.amount_nonneg C _ ht ht' _ _
  · let := hc i
    exact Envelope.amount_cyclic C _ (i:=.inr (.inr i)) (hcard i) (hC.trans_lt hr)
      rfl ht ht' m

end Marked
end
end UnitDistance.Ihara.Higher
