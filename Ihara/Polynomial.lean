module

public import Ihara.Difference
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Independent monomials of controlled difference degree

These estimates require only a surjective coordinate map. The choice of
coordinates need not identify the group with a vector space.
-/

namespace Ihara

open Module Finset
noncomputable section
set_option autoImplicit false

variable {k P ι : Type*} [Field k] [Group P]

/-- A product of functions of degrees r and s has degree at most r+s. -/
theorem product_degree {r s : ℕ} {a b : P → k} (ha : a ∈ low k P (r+1))
    (hb : b ∈ low k P (s+1)) :
    (fun x => a x * b x) ∈ low k P (r+s+1) := by
  suffices h : ∀ m r s : ℕ, r+s = m → ∀ a b : P → k, a ∈ low k P (r+1) →
      b ∈ low k P (s+1) → (fun x => a x * b x) ∈ low k P (m+1) from
    h _ _ _ rfl a b ha hb
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro r s he a b ha hb
    apply (mem_step _ _ _).mpr
    intro g
    have eq : diff (shift k P) g (fun x => a x * b x) =
        (fun x => diff (shift k P) g a x * shift k P g b x) +
        (fun x => a x * diff (shift k P) g b x) := by
      funext x
      simp only [diff_apply, Pi.sub_apply, Pi.add_apply, shift_apply]
      ring
    rw [eq]
    apply Submodule.add_mem
    · cases r with
      | zero =>
        have hz := (mem_one _ a).mp ha g
        rw [diff_apply, hz, sub_self]
        simp only [Pi.zero_apply,zero_mul,mul_zero]
        exact (low k P m).zero_mem
      | succ r =>
        have hd := (mem_step _ _ a).mp ha g
        have hs : shift k P g b ∈ low k P (s+1) := by
          have hx := level_mono (shift k P) (Nat.le_succ s) ((mem_step _ _ b).mp hb g)
          simpa only [diff_apply,sub_add_cancel] using (low k P (s+1)).add_mem hx hb
        rw [show m = r+s+1 by omega]
        exact ih (r+s) (by omega) r s rfl _ _ hd hs
    · cases s with
      | zero =>
        have hz := (mem_one _ b).mp hb g
        rw [diff_apply, hz, sub_self]
        simp only [Pi.zero_apply,zero_mul,mul_zero]
        exact (low k P m).zero_mem
      | succ s =>
        have hd := (mem_step _ _ b).mp hb g
        rw [show m = r+s+1 by omega]
        exact ih (r+s) (by omega) r s rfl _ _ ha hd

theorem power_degree {r : ℕ} {a : P → k} (ha : a ∈ low k P (r+1)) (d : ℕ) :
    (fun x => a x ^ d) ∈ low k P (r*d+1) := by
  induction d with
  | zero => simpa using const_low k P 1 le_rfl
  | succ d ih =>
    simp only [Nat.mul_succ, pow_succ]
    exact product_degree ih ha

theorem prod_degree (v : ι → P → k) (d : ι → ℕ)
    (hv : ∀ i, v i ∈ low k P (d i + 1)) (s : Finset ι) :
    (fun x => ∏ i ∈ s, v i x) ∈ low k P ((∑ i ∈ s, d i) + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const_low k P 1 le_rfl
  | @insert i s hi ih =>
    simp only [sum_insert hi, prod_insert hi]
    exact product_degree (hv i) ih

variable [Fintype ι] [DecidableEq ι] {q : ℕ}

def monomial (e : ι → Fin q) (x : ι → k) : k := ∏ i, x i ^ (e i).val

def weight (w : ι → ℕ) (e : ι → Fin q) : ℕ := ∑ i, w i * (e i).val

theorem monomial_degree (w : ι → ℕ) (c : P → ι → k)
    (hc : ∀ i, (fun x => c x i) ∈ low k P (w i+1)) (e : ι → Fin q) :
    (fun x => monomial e (c x)) ∈ low k P (weight w e+1) :=
  prod_degree (fun i x => c x i ^ (e i).val) (fun i => w i * (e i).val)
    (fun i => power_degree (hc i) _) univ

variable [Fintype k] [DecidableEq k]

/-- Interpolation of the point indicators in one variable suffices. -/
def Interpolates (L : k → Fin q → k) : Prop :=
  ∀ a x, (∑ e, L a e * x ^ e.val) = if x = a then 1 else 0

theorem monomial_span (L : k → Fin q → k) (hL : Interpolates L) :
    ⊤ ≤ Submodule.span k (Set.range (monomial (k := k) (ι := ι) (q := q))) := by
  unfold Interpolates at hL
  let B := Submodule.span k (Set.range (monomial (k := k) (ι := ι) (q := q)))
  have h (a : ι → k) : (fun x : ι → k => if x = a then (1 : k) else 0) ∈ B := by
    let coeff : (ι → Fin q) → k := fun e => ∏ i, L (a i) (e i)
    have he : (fun x : ι → k => if x = a then (1 : k) else 0) =
        ∑ e : ι → Fin q, coeff e • monomial e := by
      funext x
      have hx := Fintype.prod_sum (fun (i : ι) (e : Fin q) => L (a i) e * x i ^ e.val)
      simp only [hL, Finset.prod_mul_distrib] at hx
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coeff, monomial]
      rw [← hx]
      by_cases hxa : x = a
      · subst x
        simp
      · rw [if_neg hxa]
        obtain ⟨i, hi⟩ := not_forall.mp (fun h => hxa (funext h))
        exact (Finset.prod_eq_zero (mem_univ i) (if_neg hi)).symm
    rw [he]
    exact B.sum_mem fun e _ => B.smul_mem _ (Submodule.subset_span ⟨e,rfl⟩)
  intro u _
  have he : u = ∑ a : ι → k, u a • (fun x => if x = a then (1 : k) else 0) := by
    funext x
    simp [Finset.sum_apply, smul_eq_mul, mul_ite]
  rw [he]
  exact B.sum_mem fun a _ => B.smul_mem _ (h a)

theorem independent_powers (L : k → Fin q → k) (hL : Interpolates L)
    (hq : Fintype.card k = q) (c : P → ι → k) (hc : Function.Surjective c) :
    LinearIndependent k (fun e : ι → Fin q => fun x => monomial e (c x)) := by
  have hu : LinearIndependent k (monomial (k := k) (ι := ι) (q := q)) := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank (monomial_span L hL)
    rw [Module.finrank_pi_fintype]
    simp [Fintype.card_fun, hq]
  let F : ((ι → k) → k) →ₗ[k] (P → k) :=
    { toFun := fun v p => v (c p)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective F := by
    intro u v h
    funext x
    obtain ⟨p,rfl⟩ := hc x
    exact congrFun h p
  exact hu.map' F (LinearMap.ker_eq_bot.mpr hi)

theorem monomial_count [Fintype P] (L : k → Fin q → k) (hL : Interpolates L)
    (hq : Fintype.card k = q) (w : ι → ℕ) (c : P → ι → k) (hc : Function.Surjective c)
    (hd : ∀ i, (fun x => c x i) ∈ low k P (w i+1)) (n : ℕ) :
    (univ.filter (fun e : ι → Fin q => weight w e < n)).card ≤ dim k P n := by
  let E := {e : ι → Fin q // weight w e < n}
  let v : E → P → k := fun e x => monomial e.val (c x)
  have hi : LinearIndependent k v :=
    (independent_powers L hL hq c hc).comp (fun e : E => e.val) Subtype.val_injective
  have hs : Submodule.span k (Set.range v) ≤ low k P n := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,rfl⟩
    exact level_mono (shift k P) e.property (monomial_degree w c hd e.val)
  have h := Submodule.finrank_mono hs
  rw [finrank_span_eq_card hi, Fintype.card_subtype] at h
  exact h

end
end Ihara
