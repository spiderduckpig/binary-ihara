module

public import UnitDistance.BinaryTower.CyclicProjection

@[expose] public section

/-! The cost of one cyclic order-two condition is at most t²/(1+t)
in units of the full Hilbert polynomial. -/
namespace UnitDistance.BinaryTower.SixGrowth
open Module GroupAugmentation LinearMap Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

variable (P : Plan)

variable {G : Type} [Group G] [Fintype G]

theorem algebra_mass (G : Type) [Group G] [Fintype G] (M : ℕ) :
    weighted P M (seen (power k G) ⊤) = (P.t:ℝ) * hilbert P G M := by
  have he (i : ℕ) : seen (power k G) ⊤ i + finrank k (power k G i) =
      finrank k (A k G) := by
    have hu := seen_rank (power k G) ⊤ i
    rwa [top_inf_eq,finrank_top] at hu
  induction M with
  | zero =>
    have hh := he 0
    rw [power_zero,finrank_top] at hh
    simp [weighted,hilbert]
    linarith only [hh]
  | succ n ih =>
    have hd : seen (power k G) ⊤ (n+1) - seen (power k G) ⊤ n = (layer G n : ℝ) := by
      rw [rank_delta]
      linarith only [he n,he (n+1)]
    rw [weight_step,hd,ih,H_succ,pow_succ]
    ring

theorem advance_mass (d : ℕ → ℝ) (M : ℕ) (h : d 0 = 0) :
    weighted P (M+1) d = (P.t:ℝ) * weighted P M (fun i => d (i+1)) := by
  induction M with
  | zero => simp [weighted,sum_range_succ,h]
  | succ n ih => rw [weight_step,ih,weight_step,pow_succ,pow_succ]; ring

theorem seen_mono (U : Submodule k (V G)) (M : ℕ) :
    seen (W G) U M ≤ seen (W G) U (M+1) := by
  have hl := Submodule.finrank_mono (inf_le_inf_left U (W_anti G (Nat.le_succ M)))
  have hl' : (finrank k (U ⊓ W G (M+1) : Submodule k _) : ℝ) ≤
      finrank k (U ⊓ W G M : Submodule k _) := by exact_mod_cast hl
  linarith only [hl',seen_rank (W G) U M,seen_rank (W G) U (M+1)]

theorem grow (U : Submodule k (V G)) (M : ℕ) :
    cost P (W G) U M ≤ cost P (W G) U (M+1) := by
  have hp := (Rat.cast_pos (K:=ℝ)).mpr P.pos
  unfold cost
  rw [weight_step]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr (seen_mono U M)))

theorem cyclic (χ : Character G) (φ : A k G →ₗ[k] V G) {g : G}
    (hχ : χ.val g = 1) (ha : annihilates φ g) (h : delayed φ) (M : ℕ) :
    cost P (W G) (LinearMap.range φ) M ≤ (P.t:ℝ)^2/(1+(P.t:ℝ)) * hilbert P G M := by
  have ht := (Rat.cast_pos (K:=ℝ)).mpr P.pos
  have he := weight_le P (M:=M)
    (a:=fun i => seen (W G) (LinearMap.range φ) (i+1) + seen (W G) (LinearMap.range φ) i)
    (b:=seen (power k G) ⊤) (fun i _ => pair_rank χ φ hχ ha h i)
  rw [weight_add,algebra_mass] at he
  have hh := mul_le_mul_of_nonneg_left he ht.le
  rw [mul_add,← advance_mass P _ _ (seen_zero G _)] at hh
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have hg := grow P (LinearMap.range φ) M
  unfold cost at hg ⊢
  linarith only [hh,hg]

def Mark (φ : A k G →ₗ[k] V G) :=
  delayed φ ∧ ∃ (χ : Character G) (g : G), χ.val g = 1 ∧ annihilates φ g

theorem charge {d : ℕ} {φ : Fin d → A k G →ₗ[k] V G} (h : ∀ i, Mark (φ i)) (M : ℕ) :
    cost P (W G) (⨆ i, LinearMap.range (φ i)) M ≤ d*(P.t:ℝ)^2/(1+(P.t:ℝ)) * hilbert P G M := by
  have hs (S : Finset (Fin d)) :
      cost P (W G) (⨆ i ∈ S, LinearMap.range (φ i)) M ≤ S.card * ((P.t:ℝ)^2/(1+(P.t:ℝ))*hilbert P G M) := by
    induction S using Finset.induction_on with
    | empty =>
      have he (i : ℕ) : seen (W G) ⊥ i = 0 := by simp [seen]
      simp [cost,weighted,he]
    | @insert i S hi ih =>
      obtain ⟨hd,χ,g,hg,ha⟩ := h i
      rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm,
        Finset.iSup_insert]
      exact (cost_sup P _ _ _ _).trans (add_le_add (cyclic P χ _ hg ha hd _) ih)
  have hh := hs Finset.univ
  simp only [mem_univ,iSup_pos,Finset.card_univ,Fintype.card_fin] at hh
  apply hh.trans
  exact le_of_eq (by ring)

end
end UnitDistance.BinaryTower.SixGrowth
