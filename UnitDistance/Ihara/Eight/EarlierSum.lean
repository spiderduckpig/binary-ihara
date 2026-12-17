module

public import UnitDistance.Ihara.Eight.EarlierLabel
public import UnitDistance.Ihara.Eight.Sums

@[expose] public section

/-!
# Charging the increases at one top to distinct integer labels

Discard weights with zero increment. Every remaining weight at top i
is recovered from its pair (j,m) as m · 2^(i-j). Hence repeated charges
are impossible and the finite sum of prices bounds the full increase.
-/
namespace UnitDistance.Ihara.Eight
open Three Ranks Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {K B ι : Type} [Field K] [Ring B] [CharP B 2] [Algebra K B]
    {F : Flag K B} {x : ℕ → B} {D : ℕ → ℕ → ι → B} {S L i M : ℕ} {t : ℚ}

theorem Laws.past_step_le (h : Laws F x D S) (hf : Filtered F) (hl : F L = ⊥)
    (hi : large S L (10 + Nat.clog 2 (2*S+1)) ≤ i)
    {b : ℚ} (hb : 0 ≤ b)
    (hprice : ∀ {j k m : ℕ}, i = j+k → 10 ≤ k → 2*S < 2^(k-10) → High.label cut L j m →
      aboveCut S i (m*2^k) →
      inc F (earlier K D S i (m*2^k)) (D i (m*2^k)) t L ≤ rowPrice j m * b) :
    cost F (past K D S (i+1)) t L - cost F (past K D S i) t L ≤ Prices.R * b := by
  let f (w : ℕ) := if aboveCut S i w then inc F (earlier K D S i w) (D i w) t L else 0
  let W := (range ((L+1)*2^i)).filter fun w => f w ≠ 0
  have hsum : (∑ w ∈ range ((L+1)*2^i), f w) = ∑ w ∈ W, f w := by
    symm
    refine sum_subset (filter_subset _ _) fun w hw hn => ?_
    exact by_contra fun he => hn (mem_filter.mpr ⟨hw,he⟩)
  have he (w : ↥W) : ∃ u : ℕ × ℕ, High.label cut L u.1 u.2 ∧
      w.val = u.2 * 2^(i-u.1) ∧ f w.val ≤ rowPrice u.1 u.2 * b := by
    have hn : f w.val ≠ 0 := (mem_filter.mp w.property).2
    have ha : aboveCut S i w.val := by
      by_contra ha
      exact hn (ite_eq_right ha)
    have hv : f w.val = inc F (earlier K D S i w.val) (D i w.val) t L := ite_eq_left ha
    rw [hv] at hn
    obtain ⟨j,k,m,hik,hw,hk,hs,hd⟩ := h.inc_label hf hl hi ha hn
    refine ⟨(j,m),hd,?_,?_⟩
    · change w.val = m * 2^(i-j)
      rw [show i-j = k by omega,hw]
    · rw [hv,hw]
      rw [hw] at ha
      exact hprice hik hk hs hd ha
  choose g hg using he
  have hinj : Set.InjOn g ↑W.attach := by
    intro w _ v _ hgv
    apply Subtype.ext
    rw [(hg w).2.1,(hg v).2.1,hgv]
  rw [past_step h hf hl]
  change (∑ w ∈ range ((L+1)*2^i), f w) ≤ _
  rw [hsum,← sum_attach W f]
  exact price_weighted_sum_le W.attach g hinj (fun w _ => (hg w).1) hb
    (fun w _ => (hg w).2.2)

/-- Sum the price bound over an arbitrary number of successive tops. -/
theorem Laws.past_add_le (h : Laws F x D S) (hf : Filtered F) (hl : F L = ⊥)
    (hM : large S L (10 + Nat.clog 2 (2*S+1)) ≤ M)
    {b : ℚ} (hb : 0 ≤ b)
    (hprice : ∀ {i j k m : ℕ}, M ≤ i → i = j+k → 10 ≤ k → 2*S < 2^(k-10) →
      High.label cut L j m → aboveCut S i (m*2^k) →
      inc F (earlier K D S i (m*2^k)) (D i (m*2^k)) t L ≤ rowPrice j m * b)
    (n : ℕ) :
    cost F (past K D S (M+n)) t L ≤ cost F (past K D S M) t L + n * (Prices.R * b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := Nat.le_add_right M n
    have hs := h.past_step_le (t:=t) hf hl (hM.trans hm) hb (fun {_ _ _} => hprice hm)
    rw [← Nat.add_assoc,Nat.cast_succ,add_mul,one_mul]
    linarith

end
end UnitDistance.Ihara.Eight
