module

public import UnitDistance.BinaryTower.TenGrowth
public import UnitDistance.GroupAugmentationGenerators
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! A uniform centralizer tail for the ten-mark construction.
Only the first two augmentation layers of the quotient are input. -/
namespace UnitDistance.BinaryTower.TenGrowth
open GroupAugmentation Finset Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

section Products
variable {Q : Type} [Group Q] {d : ℕ} (u : Fin d → Q)

def letter (i : Fin d) : A k Q := delta k (u i) - 1

theorem first_span (hu : Subgroup.closure (Set.range u) = ⊤) :
    power k Q 1 ≤ Submodule.span k (Set.range (letter u)) ⊔ power k Q 2 := by
  rw [power_succ_eq_generatorImage k Q u hu 0]
  apply iSup_le
  rintro i _ ⟨x,_,rfl⟩
  let a := augmentation k Q x
  have hx : x - a • (1 : A k Q) ∈ power k Q 1 := by
    simp [power_one,a]
  have hm := mul_mem_succ k Q hx (b := letter u i) (by simp [letter])
  have hi : letter u i ∈ Submodule.span k (Set.range (letter u)) :=
    Submodule.subset_span (Set.mem_range_self _)
  apply Submodule.mem_sup.mpr
  refine ⟨_,Submodule.smul_mem _ a hi,_,hm,?_⟩
  change a • letter u i + (x - a • 1) * letter u i = x * letter u i
  rw [sub_mul,smul_mul_assoc,one_mul,add_comm,sub_add_cancel]

theorem first_le [Fintype Q] (hu : Subgroup.closure (Set.range u) = ⊤) :
    layer Q 1 ≤ d := by
  let S := Submodule.span k (Set.range (letter u))
  have hr : finrank k S ≤ Fintype.card (Fin d) := finrank_range_le_card (letter u)
  rw [Fintype.card_fin] at hr
  have he := Submodule.finrank_sup_add_finrank_inf_eq S (power k Q 2)
  have hm : finrank k (power k Q 1) ≤ finrank k ↥(S ⊔ power k Q 2) :=
    Submodule.finrank_mono (first_span u hu)
  change finrank k (power k Q 1) - finrank k (power k Q 2) ≤ d
  omega

abbrev Coeff (d : ℕ) := Fin d × Fin d → k

/-- Evaluate a matrix of binary coefficients on the ordered products. -/
def evaluate : Coeff d →ₗ[k] A k Q where
  toFun c := ∑ ij : Fin d × Fin d, c ij • (letter u ij.1 * letter u ij.2)
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' r a := by simp [Finset.smul_sum,mul_smul]

theorem second_span (hu : Subgroup.closure (Set.range u) = ⊤) :
    power k Q 2 ≤ LinearMap.range (evaluate u) ⊔ power k Q 3 := by
  rw [power_succ_eq_generatorImage k Q u hu 1]
  apply iSup_le
  rintro i _ ⟨x,hx,rfl⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (first_span u hu hx)
  change (a+b)*letter u i ∈ _
  rw [add_mul]
  apply Submodule.mem_sup.mpr
  refine ⟨_,?_,_,mul_mem_succ k Q hb (b:=letter u i) (by simp [letter]),rfl⟩
  clear hx
  induction ha using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j,rfl⟩ := hz
    refine ⟨fun ij => if ij = (j,i) then 1 else 0,?_⟩
    simp [evaluate,ite_smul]
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

/-- Relations vanish to third order. Their images in the space of
coefficients may overlap in up to two dimensions. -/
theorem seven [Fintype Q] (v : Fin 7 → Q) (hv : Subgroup.closure (Set.range v) = ⊤)
    (U V : Submodule k (Coeff 7))
    (hu : U ≤ (power k Q 3).comap (evaluate v))
    (hw : V ≤ (power k Q 3).comap (evaluate v))
    (du : 6 ≤ finrank k U) (dv : 6 ≤ finrank k V)
    (ho : finrank k (U ⊓ V : Submodule k (Coeff 7)) ≤ 2) :
    layer Q 1 ≤ 7 ∧ layer Q 2 ≤ 39 := by
  have hh : finrank k (Coeff 7) ≤ 49 := by
    rw [finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin]
  exact ⟨first_le v hv,two_families (evaluate v) (second_span v hv) hh U V hu hw du dv ho⟩

end Products

variable {G Q : Type} [Group G] [Group Q] [Fintype G] [Fintype Q]

def T : ℝ := 399/2500
def R : ℝ := 25/4

theorem pos : 0 < T := by norm_num [T]
theorem base_pos : 0 < R := by norm_num [R]
theorem ratio : R*T = 399/400 := by norm_num [R,T]
theorem radius : R*T < 1 := by rw [ratio]; norm_num

theorem layer_bound (h₁ : layer Q 1 ≤ 7) (h₂ : layer Q 2 ≤ 39) (i : ℕ) :
    (layer Q i : ℝ) ≤ 2 * R^i := by
  induction i using Nat.twoStepInduction with
  | zero =>
    have h : (layer Q 0 : ℝ) ≤ 1 := by exact_mod_cast layer_zero Q
    rw [pow_zero,mul_one]
    exact h.trans (by norm_num)
  | one =>
    have h : (layer Q 1 : ℝ) ≤ 7 := by exact_mod_cast h₁
    exact h.trans (by norm_num [R])
  | more i ih _ =>
    have hr := base_pos
    have hh : (layer Q (i+2) : ℝ) ≤ (layer Q i : ℝ)*39 := by
      exact_mod_cast (layer_add Q i 2).trans (Nat.mul_le_mul_left _ h₂)
    rw [pow_add,← mul_assoc]
    exact hh.trans (mul_le_mul ih (by norm_num [R]) (by norm_num) (by positivity))

theorem trunc_bound (h₁ : layer Q 1 ≤ 7) (h₂ : layer Q 2 ≤ 39) (n : ℕ) :
    (truncDim Q (n+1) : ℝ) ≤ 3 * R^n := by
  have hr := base_pos
  have h (i : ℕ) : (truncDim Q i : ℝ) ≤ R^i := by
    induction i with
    | zero =>
      rw [truncDim,power_zero,finrank_top,Nat.sub_self,Nat.cast_zero,pow_zero]
      exact zero_le_one
    | succ i ih =>
      rw [trunc_succ,Nat.cast_add,pow_succ]
      apply (add_le_add ih (layer_bound h₁ h₂ i)).trans
      have hh := pow_nonneg hr.le i
      unfold R at *
      linarith
  rw [trunc_succ,Nat.cast_add]
  exact (add_le_add (h n) (layer_bound h₁ h₂ n)).trans (by linarith)

theorem layer_upper (f : G →* Q) (hf : Function.Surjective f)
    (h₁ : layer Q 1 ≤ 7) (h₂ : layer Q 2 ≤ 39)
    {K : ℕ} (hk : Nat.card f.ker ≤ K) (n : ℕ) :
    (layer G n : ℝ) ≤ 3 * K * R^n := by
  have hn : layer G n ≤ truncDim G (n+1) := by rw [trunc_succ]; omega
  have h := (hn.trans (trunc_le f hf (n+1))).trans
    (Nat.mul_le_mul_right (truncDim Q (n+1)) hk)
  have hu : (layer G n : ℝ) ≤ K * (truncDim Q (n+1) : ℝ) := by exact_mod_cast h
  apply (hu.trans (mul_le_mul_of_nonneg_left (trunc_bound h₁ h₂ n)
    (Nat.cast_nonneg K))).trans
  rw [← mul_assoc,mul_comm (K : ℝ)]

def tail (G : Type) [Group G] (n M : ℕ) :=
  12*T * ∑ i ∈ range M, (layer G (n+i) : ℝ) * T^(n+i)

def limit (K n : ℕ) := 2400 * (K : ℝ) * (R*T)^n

theorem deadline (K : ℕ) : ∃ n, limit K n < 1 := by
  have hc : 0 < 2400 * (K : ℝ) + 1 := by positivity
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hc) radius
  refine ⟨n,?_⟩
  have ht := pos
  have hr := base_pos
  have hp : 0 ≤ (R*T)^n := by positivity
  have h := (lt_div_iff₀ hc).mp hn
  unfold limit
  linarith

theorem partial_sum (M : ℕ) : ∑ i ∈ range M, (R*T)^i ≤ 400 := by
  have h (n : ℕ) : (∑ i ∈ range n, (R*T)^i) + 400 * (R*T)^n = 400 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,pow_succ]
      rw [ratio] at ih ⊢
      linarith
  have ht := pos
  have hr := base_pos
  have hp : 0 ≤ (R*T)^M := by positivity
  linarith [h M]

theorem small_tail (f : G →* Q) (hf : Function.Surjective f)
    (h₁ : layer Q 1 ≤ 7) (h₂ : layer Q 2 ≤ 39)
    {K : ℕ} (hk : Nat.card f.ker ≤ K) (n M : ℕ) :
    tail G n M ≤ limit K n := by
  have ht := pos
  have hr := base_pos
  have hh (i : ℕ) : (layer G (n+i) : ℝ)*T^(n+i) ≤
      (3*(K:ℝ)*(R*T)^n)*(R*T)^i := by
    apply (mul_le_mul_of_nonneg_right (layer_upper f hf h₁ h₂ hk (n+i))
      (by positivity : 0 ≤ T^(n+i))).trans
    rw [mul_assoc (3*(K:ℝ)),← mul_pow,pow_add,← mul_assoc]
  unfold tail
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s:=range M) (fun i _ => hh i))
    (by positivity : 0 ≤ 12*T)).trans
  rw [← Finset.mul_sum]
  have hc : 12*T ≤ 2 := by norm_num [T]
  calc
    _ ≤ 2 * (3*(K:ℝ)*(R*T)^n * 400) :=
      mul_le_mul hc (mul_le_mul_of_nonneg_left (partial_sum M) (by positivity))
        (by positivity) (by norm_num)
    _ = limit K n := by unfold limit; ring

/-- A single cutoff works simultaneously for every finite group, every
normal subgroup of size at most (m+1)^m, and every truncation length. -/
theorem uniform (m : ℕ) :
    ∃ n : ℕ, ∀ (G : Type) [Group G] [Fintype G] (N : Subgroup G) [N.Normal],
      Nat.card N ≤ (m+1)^m → layer (G ⧸ N) 1 ≤ 7 → layer (G ⧸ N) 2 ≤ 39 →
      ∀ M, tail G n M < 1 := by
  obtain ⟨n,hn⟩ := deadline ((m+1)^m)
  refine ⟨n,?_⟩
  intro G _ _ N _ hk h₁ h₂ M
  let _ := Fintype.ofFinite (G ⧸ N)
  have hh : Nat.card (QuotientGroup.mk' N).ker ≤ (m+1)^m := by
    rw [QuotientGroup.ker_mk']
    exact hk
  exact lt_of_le_of_lt (small_tail (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
    h₁ h₂ hh n M) hn

end
end UnitDistance.BinaryTower.TenGrowth