module

public import UnitDistance.Ihara.Eight.ShiftFamily
public import UnitDistance.Ihara.Eight.Specialize
public import UnitDistance.Ihara.Eight.Earlier.Basic

@[expose] public section

/-!
# Ordering the folded relations by independent Taylor rows

Every folded relation can be placed arbitrarily high on the integer
grid. Finite generation of the folded row space selects a bounded set
of positions covering them all. At any fixed number of shifts, one
filtered specialization is valid on the resulting finite family.
-/
namespace UnitDistance.Ihara.Eight
open Three (Flag constraints)
open Three.Operators Ranks
open UnitDistance.BinaryTower.Presentation (eval)
set_option autoImplicit false
noncomputable section

variable {K B : Type} [Field K] [Ring B] [Algebra K B]
    {L S i v : ℕ}

/-- Scaling by a positive integer power of two preserves the absolute allowance. -/
theorem aboveCut_scale (hv : aboveCut S i v) (n : ℕ) :
    aboveCut S (n+i) (2^n*v) := by
  unfold aboveCut at hv ⊢
  have hp : 0 < 2^n := by positivity
  have h := Nat.mul_lt_mul_of_pos_left hv hp
  rw [Nat.mul_add] at h
  rw [pow_add,Nat.mul_left_comm cut.a,Nat.mul_left_comm cut.b]
  exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_mul_of_pos_left S hp) _) h

private abbrev Position (L S : ℕ) :=
  {a : ℕ × ℕ // L ≤ a.1 ∧ 2^L ∣ a.2 ∧ aboveCut S a.1 a.2}

variable [Algebra (ZMod 2) B] {F : Flag K B} {x : Fin 8 → B}
    {r M : ℕ} {t C : ℚ}
variable (hf : Filtered F) (hl : F L = ⊥) (hx : ∀ i, x i ∈ F 1)
    (hr : L < 2^r) (h0 : ∀ p ∈ constraints 6 cut L (2^r), eval x p = 0)
include hf hl hx hr h0

/-- The grid may start above any prescribed absolute pole allowance. -/
private theorem position_cover (S : ℕ) :
    raw K x (constraints 6 cut L (2^r)) ≤
      ⨆ a : Position L S, row K (Δ r x (2^a.val.1) a.val.2) := by
  refine iSup_le fun p => iSup_le fun hp => ?_
  obtain ⟨q,hq,rfl⟩ := hp
  rcases hq with h | ⟨s,j,m,ha,rfl⟩
  · rw [hf.D_zero hl hx (Three.rev_level h)]
    exact bot_le
  have hm : cut.a*2^j < cut.b*m := by
    rcases ha with ⟨rfl,rfl⟩ | ⟨_,_,h,_⟩
    · rw [pow_zero,mul_one,Nat.mul_comm]
      exact cut.hi.trans_le (Nat.mul_le_mul_right _ (by decide))
    exact h
  obtain ⟨k,hk,hΔ⟩ := Δ_large hf hl hx hr h0 hm s (S+2^L)
  have hL : L ≤ k := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h.le
    omega
  have hpos : aboveCut S (k+j) (m*2^k) := by
    have h := Nat.mul_le_mul_right (2^k) (show cut.a*2^j+1 ≤ cut.b*m from hm)
    rw [Nat.add_mul,Nat.one_mul] at h
    rw [aboveCut,Nat.add_comm k j,pow_add,← Nat.mul_assoc,← Nat.mul_assoc cut.b]
    exact (Nat.add_lt_add_left ((Nat.le_add_right S (2^L)).trans_lt hk) _).trans_le h
  change row K (Three.translate 6 L r x s j m) ≤ _
  rw [← hΔ]
  exact le_iSup_of_le (⟨(k+j,m*2^k),hL.trans (Nat.le_add_right _ _),
    dvd_mul_of_dvd_right (pow_dvd_pow 2 hL) m,hpos⟩ : Position L S) le_rfl

variable [FiniteDimensional K B] (ht : 0 < t) (ht' : t < 1)
include ht ht'

/-- The starting top N is independent of s. The specialization used in
the proof is chosen only after s has been fixed. -/
theorem raw_shifted_le (S : ℕ)
    (hfin : ∀ i, FiniteDimensional K (past K (wideD (revOrbit r x)) S i)) (M : ℕ) :
    ∃ N, M ≤ N ∧ ∀ s : ℕ,
      (s : ℚ) * cost F (raw K x (constraints 6 cut L (2^r))) t L ≤
        cost F (past K (wideD (revOrbit r x)) S (N+7*s)) t L := by
  let D := wideD (revOrbit r x)
  let R := raw K x (constraints 6 cut L (2^r))
  let d : Position L S → Fin 8 → B := fun a => Δ r x (2^a.val.1) a.val.2
  have hc : IsCompactElement R :=
    (Submodule.fg_iff_compact R).mp (Module.Finite.iff_fg.mp inferInstance)
  obtain ⟨T,hT⟩ := hc.exists_finset_of_le_iSup (fun a => row K (d a))
    (position_cover hf hl hx hr h0 S)
  let c : ↥T → Fin 8 → B := fun a => d a.val
  let b : ↥T → ℕ → B := fun a => D a.val.val.1 a.val.val.2
  have hR : R ≤ ⨆ a : ↥T, row K (c a) :=
    hT.trans (iSup_le fun a => iSup_le fun ha => le_iSup_of_le (⟨a,ha⟩ : ↥T) le_rfl)
  let size : Position L S → ℕ := fun a => a.val.1 + a.val.2
  let N := max M (T.sup size)
  have hb (a : ↥T) : a.val.val.1 ≤ N ∧ a.val.val.2 ≤ N := by
    have h : a.val.val.1 + a.val.val.2 ≤ N :=
      (Finset.le_sup (f:=size) a.property).trans (le_max_right _ _)
    omega
  refine ⟨N,le_max_left _ _,fun s => ?_⟩
  obtain ⟨ℓ,hdiag,hℓ⟩ := specialize_shift hf hl hx hr h0 N N s
  have : FiniteDimensional K (past K D S (N+7*s)) := hfin _
  refine cost_shifted_rows (Y:=past K D S (N+7*s)) hf ht ht' r x b c ℓ hℓ hR
    (past_stable K D S _) ?_ ?_
  · intro a p hp
    have hi := (hb a).1
    change (U r x ^ p) (wideD (revOrbit r x) a.val.val.1 a.val.val.2) ∈ _
    rw [U_pow_wideD hf hl hx hr a.val.property.2.1]
    exact past_stable K D S _ _ _ (mem_past (by omega) (aboveCut_scale a.val.property.2.2 (7*p)))
  · intro a p hp
    have h := a.val.property
    exact hdiag _ (hb a).1 _ (hb a).2 h.1 h.2.1
      ((Nat.le_add_right _ _).trans_lt h.2.2) p hp

/-- An eventual bound on the price of one top gives seven times that
bound for all relations in the cyclic presentation. -/
theorem raw_cost_of_past
    (hfin : ∀ i, FiniteDimensional K (past K (wideD (revOrbit r x)) (High.slack cut (L+2) L L) i))
    (hstep : let P := fun i => cost F (past K (wideD (revOrbit r x)) (High.slack cut (L+2) L L) i) t L
             ∀ i, M ≤ i → P (i+1) - P i ≤ C) :
    cost F (raw K x (constraints 6 cut L (2^r))) t L ≤ 7*C := by
  obtain ⟨N,hN,h⟩ := raw_shifted_le hf hl hx hr h0 ht ht' _ hfin M
  let P := fun i => cost F (past K (wideD (revOrbit r x)) (High.slack cut (L+2) L L) i) t L
  exact cycle_cost_le (P:=P) (M:=N) h (fun i hi => hstep i (hN.trans hi))

theorem raw_cost_of_step [CharP B 2]
    (hstep : let P := fun i => cost F (past K (wideD (revOrbit r x)) (High.slack cut (L+2) L L) i) t L
             ∀ i, M ≤ i → P (i+1) - P i ≤ C) :
    cost F (raw K x (constraints 6 cut L (2^r))) t L ≤ 7*C :=
  raw_cost_of_past hf hl hx hr h0 ht ht' (past_finite (wide_laws hf hx h0) hf hl) hstep

end
end UnitDistance.Ihara.Eight
