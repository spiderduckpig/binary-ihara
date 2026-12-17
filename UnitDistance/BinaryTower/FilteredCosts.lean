module

public import UnitDistance.BinaryTower.StagePrice

@[expose] public section

/-! Costs of actual subspaces with the filtration induced from a
single ambient space. Projection is used before taking dimensions. -/
namespace UnitDistance.BinaryTower.SixGrowth
open Module Submodule Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

variable (P : Plan)

def hilbert (G : Type) [Group G] (M : ℕ) :=
  ∑ i ∈ range M, (layer G i : ℝ)*(P.t:ℝ)^i

def residual (G : Type) [Group G] (n M : ℕ) :=
  12*(P.t:ℝ) * ∑ i ∈ range M, (layer G (n+i) : ℝ)*(P.t:ℝ)^(n+i)

variable {V Y : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]

theorem rank_map (U : Submodule k V) (f : V →ₗ[k] Y) :
    finrank k (U.map f) + finrank k (U ⊓ LinearMap.ker f : Submodule k V) =
      finrank k U := by
  have he := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at he
  let Z := LinearMap.ker (f.domRestrict U)
  have hi : Z.map U.subtype = U ⊓ LinearMap.ker f := by
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w.property,hw⟩
    · rintro ⟨hu,hf⟩
      exact ⟨⟨_,hu⟩,hf,rfl⟩
  rw [← hi,← (Z.equivMapOfInjective U.subtype U.subtype_injective).finrank_eq]
  exact he

variable (W : ℕ → Submodule k V)

def seen (U : Submodule k V) (n : ℕ) : ℝ := finrank k (U.map (W n).mkQ)

theorem seen_rank (U : Submodule k V) (n : ℕ) :
    seen W U n + finrank k (U ⊓ W n : Submodule k V) = finrank k U := by
  have he := rank_map U (W n).mkQ
  rw [ker_mkQ] at he
  unfold seen
  exact_mod_cast he

def weighted (M : ℕ) (d : ℕ → ℝ) :=
  (1-(P.t:ℝ))*(∑ i ∈ range M, (P.t:ℝ)^i*d i) + (P.t:ℝ)^M*d M

def cost (U : Submodule k V) (M : ℕ) := weighted P M (seen W U)

theorem weight_le {M : ℕ} {a b : ℕ → ℝ} (h : ∀ i ≤ M, a i ≤ b i) :
    weighted P M a ≤ weighted P M b := by
  have hp := (Rat.cast_pos (K:=ℝ)).mpr P.pos
  have h1 : 0 ≤ 1-(P.t:ℝ) := sub_nonneg.mpr (by exact_mod_cast P.lt.le)
  exact add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum (fun i hi =>
    mul_le_mul_of_nonneg_left (h i (mem_range.mp hi).le) (by positivity))) h1)
    (mul_le_mul_of_nonneg_left (h M le_rfl) (by positivity))

theorem weight_add (M : ℕ) (a b : ℕ → ℝ) :
    weighted P M (fun i => a i + b i) = weighted P M a + weighted P M b := by
  simp only [weighted,mul_add,sum_add_distrib]
  ring

theorem cost_mono {U V' : Submodule k V} (h : U ≤ V') (M : ℕ) :
    cost P W U M ≤ cost P W V' M := by
  apply weight_le
  intro i _
  exact Nat.cast_le.mpr (Submodule.finrank_mono (map_mono h))

theorem cost_add (U V' : Submodule k V) (M : ℕ) :
    cost P W (U ⊔ V') M + cost P W (U ⊓ V') M ≤ cost P W U M + cost P W V' M := by
  unfold cost
  rw [← weight_add,← weight_add]
  apply weight_le
  intro i _
  have hi : (U ⊓ V').map (W i).mkQ ≤ U.map (W i).mkQ ⊓ V'.map (W i).mkQ :=
    le_inf (map_mono inf_le_left) (map_mono inf_le_right)
  unfold seen
  erw [Submodule.map_sup U V' (W i).mkQ]
  have hh := add_le_add_right (Submodule.finrank_mono hi)
    (finrank k ((U.map (W i).mkQ) ⊔ (V'.map (W i).mkQ) : Submodule k _))
  rw [Submodule.finrank_sup_add_finrank_inf_eq] at hh
  exact_mod_cast hh

theorem cost_nonneg (U : Submodule k V) (M : ℕ) : 0 ≤ cost P W U M := by
  have ht := (Rat.cast_pos (K:=ℝ)).mpr P.pos
  have hp : 0 ≤ 1-(P.t:ℝ) := sub_nonneg.mpr (by exact_mod_cast P.lt.le)
  unfold cost weighted seen
  positivity

theorem cost_sup (U V' : Submodule k V) (M : ℕ) :
    cost P W (U ⊔ V') M ≤ cost P W U M + cost P W V' M :=
  (le_add_of_nonneg_right (cost_nonneg P W (U ⊓ V') M)).trans (cost_add P W U V' M)

theorem weight_step (d : ℕ → ℝ) (M : ℕ) :
    weighted P (M+1) d = weighted P M d + (P.t:ℝ)^(M+1) * (d (M+1) - d M) := by
  rw [weighted,weighted,sum_range_succ,pow_succ]; ring

theorem weight_const (M : ℕ) (a : ℝ) : weighted P M (fun _ => a) = a := by
  induction M with
  | zero => simp [weighted]
  | succ M ih => rw [weight_step,ih,sub_self,mul_zero,add_zero]

end
end UnitDistance.BinaryTower.SixGrowth
