module

public import Ihara.Polynomial
public import Ihara.Hilbert
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# Lower bounds for Hilbert values from coordinates

Cumulative dimensions suffice. There is no requirement that the leading
forms of the chosen coordinates be algebraically independent.
-/

namespace Ihara

open Module Finset
noncomputable section
set_option autoImplicit false

theorem mass_threshold (t : ℚ) {N r : ℕ} (hr : r < N) :
    mass t N (fun n => if r < n then 1 else 0) = t^(r+1) := by
  have he : Stable (fun n => if r < n then 1 else 0) (r+1) := by
    intro n hn
    simp [show r < n+1 by omega, show r < n by omega]
  rw [mass_end t he N hr, mass, if_pos (by omega : r < r+1)]
  rw [sum_eq_zero]
  · ring
  · intro i hi
    simp [show ¬r < i by have := mem_range.mp hi; omega]

variable {k P ι : Type*} [Field k] [Group P] [Fintype P]
    [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k] {q : ℕ}

theorem coordinate_mass (L : k → Fin q → k) (hL : Interpolates L)
    (hq : Fintype.card k = q) (w : ι → ℕ) (c : P → ι → k) (hc : Function.Surjective c)
    (hd : ∀ i, (fun x => c x i) ∈ low k P (w i+1)) {t : ℚ} (ht : 0 < t) (ht' : t < 1) :
    ∏ i, (∑ j : Fin q, t^(w i * j.val)) ≤ hilbert k P t := by
  let E := ι → Fin q
  let m := Fintype.card P + (∑ e : E, weight w e) + 1
  have hm : Fintype.card P ≤ m := by unfold m; omega
  have hw (e : E) : weight w e < m := by
    have h : weight w e ≤ ∑ u : E, weight w u :=
      single_le_sum (f := fun u : E => weight w u) (fun _ _ => Nat.zero_le _) (mem_univ e)
    unfold m
    omega
  let a : E → ℕ → ℚ := fun e n => if weight w e < n then 1 else 0
  have hdim (n : ℕ) : (∑ e, a e n) ≤ dims k P n := by
    unfold a dims
    rw [← sum_filter]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast monomial_count L hL hq w c hc hd n
  have h := mass_mono ht ht' m hdim
  rw [mass_sum t m univ a, mass_dims k P t m hm] at h
  have hsum : (∑ e : E, mass t m (a e)) = t * (∏ i, ∑ j : Fin q, t^(w i*j.val)) := by
    rw [Fintype.prod_sum, mul_sum]
    refine sum_congr rfl ?_
    intro e _
    rw [mass_threshold t (hw e), weight, pow_succ', Finset.prod_pow_eq_pow_sum]
  rw [hsum] at h
  exact le_of_mul_le_mul_left h ht

def weights (a b : ℕ) : Fin a ⊕ Fin b → ℕ := Sum.elim (fun _ => 1) (fun _ => 2)

/-- A degree-one family and a degree-two family can be checked separately.
The map to the product of the coordinate sets must be surjective. -/
structure Chart (k P : Type*) [Field k] [Group P] (a b : ℕ) where
  coord : P → (Fin a ⊕ Fin b) → k
  onto : Function.Surjective coord
  degree : ∀ i, (fun x => coord x i) ∈ low k P (weights a b i + 1)

def binaryCoeffs (a : ZMod 2) (e : Fin 2) : ZMod 2 :=
  if e.val = 0 then 1 - a else 1

def ternaryCoeffs (a : ZMod 3) (e : Fin 3) : ZMod 3 :=
  if e.val = 0 then 1 - a^2 else if e.val = 1 then 2*a else -1

theorem binary_interpolates : Interpolates binaryCoeffs := by
  unfold Interpolates
  decide +kernel

theorem ternary_interpolates : Interpolates ternaryCoeffs := by
  unfold Interpolates
  decide +kernel

theorem chart_binary {a b : ℕ} (C : Chart (ZMod 2) P a b) {t : ℚ}
    (ht : 0 < t) (ht' : t < 1) :
    (1+t)^a * (1+t^2)^b ≤ hilbert (ZMod 2) P t := by
  have h := coordinate_mass binaryCoeffs binary_interpolates (ZMod.card 2)
    (weights a b) C.coord C.onto C.degree ht ht'
  simpa [Fintype.prod_sum_type, weights, Fin.sum_univ_two] using h

theorem chart_ternary {a b : ℕ} (C : Chart (ZMod 3) P a b) {t : ℚ}
    (ht : 0 < t) (ht' : t < 1) :
    (1+t+t^2)^a * (1+t^2+t^4)^b ≤ hilbert (ZMod 3) P t := by
  have h := coordinate_mass ternaryCoeffs ternary_interpolates (ZMod.card 3)
    (weights a b) C.coord C.onto C.degree ht ht'
  simpa [Fintype.prod_sum_type, weights, Fin.sum_univ_three, ← add_assoc] using h

end
end Ihara
