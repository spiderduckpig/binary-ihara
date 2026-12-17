module

public import UnitDistance.Ihara.Eight.Earlier
public import UnitDistance.Ihara.Eight.Large

@[expose] public section

/-!
# From nonzero increments to exact labels

The lower index of a surviving position can be forced above any
prescribed bound. This removes the absolute allowance in the narrow
interval, including for the distinguished label (0,4).
-/
namespace UnitDistance.Ihara.Eight
open Three Ranks
set_option autoImplicit false
noncomputable section

variable {K B ι : Type} [Field K] [Ring B] [CharP B 2] [Algebra K B]
    {F : Flag K B} {x : ℕ → B} {D : ℕ → ℕ → ι → B}
    {S L N i w : ℕ} {t : ℚ}

theorem Laws.inc_label_at (h : Laws F x D S) (hf : Filtered F) (hl : F L = ⊥)
    (hi : large S L N ≤ i) (ha : aboveCut S i w)
    (hne : inc F (earlier K D S i w) (D i w) t L ≠ 0) :
    ∃ j k m, i = j+k ∧ w = m*2^k ∧ N ≤ k ∧ 2*S < 2^k ∧ High.label cut L j m := by
  have hs : 2*S < 2^i :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (show Nat.clog 2 (2*S+1) ≤ i by
      unfold large at hi
      omega)
  obtain ⟨k,m,hk,rfl,ho,hb,hw⟩ := h.inc_narrow hf hl (by omega) ha hne
  have hik : i = i-k+k := (Nat.sub_add_cancel hk).symm
  obtain ⟨hn,hs',h₁,h₂⟩ := large_bounds hi hik ha hb hw
  refine ⟨i-k,k,m,hik,rfl,hn,hs',?_⟩
  rcases ho with ⟨hlt,hm⟩|⟨he,hm⟩
  · exact .inr ⟨by omega,hm,h₁,h₂,hw⟩
  · exact .inl ⟨by omega,hm⟩

/-- Leave ten bits of room for every companion calculation. -/
theorem Laws.inc_label (h : Laws F x D S) (hf : Filtered F) (hl : F L = ⊥)
    (hi : large S L (10 + Nat.clog 2 (2*S+1)) ≤ i) (ha : aboveCut S i w)
    (hne : inc F (earlier K D S i w) (D i w) t L ≠ 0) :
    ∃ j k m, i = j+k ∧ w = m*2^k ∧ 10 ≤ k ∧ 2*S < 2^(k-10) ∧ High.label cut L j m := by
  obtain ⟨j,k,m,hik,hw,hn,_,hd⟩ := h.inc_label_at hf hl hi ha hne
  exact ⟨j,k,m,hik,hw,by omega,(Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp
    (show Nat.clog 2 (2*S+1) ≤ k-10 by omega),hd⟩

theorem Laws.inc_zero_of_unlisted (h : Laws F x D S) (hf : Filtered F) (hl : F L = ⊥)
    (hi : large S L (10 + Nat.clog 2 (2*S+1)) ≤ i) (ha : aboveCut S i w)
    (hu : ∀ j k m, i = j+k → w = m*2^k → 10 ≤ k → 2*S < 2^(k-10) →
      ¬ High.label cut L j m) :
    inc F (earlier K D S i w) (D i w) t L = 0 := by
  by_contra hne
  obtain ⟨j,k,m,hik,hw,hk,hs,hd⟩ := h.inc_label hf hl hi ha hne
  exact hu j k m hik hw hk hs hd

end
end UnitDistance.Ihara.Eight
