module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# A lifting lemma for triangular systems at a branch

An update solves one linear equation exactly, using the already corrected
earlier coordinates. Future corrections enter either quadratically or with
a coefficient in the maximal ideal. This gains one full power of the ideal.
-/
namespace UnitDistance.Ihara.Adic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {R : Type} [CommRing R] {I : Ideal R} {n : ℕ}

def Near (I : Ideal R) (n : ℕ) (x y : R) : Prop :=
  Ideal.Quotient.mk (I^n) x = Ideal.Quotient.mk (I^n) y

namespace Near
variable {a b c d : R}

theorem sub : Near I n a b ↔ a-b ∈ I^n := Ideal.Quotient.eq
theorem one : Near I 1 a b ↔ a-b ∈ I := by rw [sub,pow_one]
theorem small : Near I 1 a 0 ↔ a ∈ I := by rw [one,sub_zero]

@[refl] theorem refl (x : R) : Near I n x x := rfl
@[symm] theorem symm (h : Near I n a b) : Near I n b a := Eq.symm h
theorem trans (h : Near I n a b) (h' : Near I n b c) : Near I n a c := Eq.trans h h'

theorem weaker {m : ℕ} (h : Near I n a b) (hm : m ≤ n) : Near I m a b :=
  sub.mpr (Ideal.pow_le_pow_right hm (sub.mp h))

theorem add (h : Near I n a b) (h' : Near I n c d) : Near I n (a+c) (b+d) := by
  unfold Near at *
  rw [map_add,map_add,h,h']

theorem mul (h : Near I n a b) (h' : Near I n c d) : Near I n (a*c) (b*d) := by
  unfold Near at *
  rw [map_mul,map_mul,h,h']

theorem pow (h : Near I n a b) (m : ℕ) : Near I n (a^m) (b^m) := by
  unfold Near at *
  rw [map_pow,map_pow,h]

theorem small_mul (h : Near I n a b) (hc : c ∈ I) :
    Near I (n+1) (a*c) (b*c) := by
  rw [sub,← sub_mul,pow_succ]
  exact Ideal.mul_mem_mul (sub.mp h) hc

theorem gain (h : Near I n a b) (h' : Near I n c d) (hb : b ∈ I) (hc : c ∈ I) :
    Near I (n+1) (a*c) (b*d) := by
  apply (h.small_mul hc).trans
  rw [mul_comm b c,mul_comm b d]
  exact h'.small_mul hb

theorem unit [IsAdicComplete I R] (h : Near I 1 a b) (hb : IsUnit b) : IsUnit a := by
  obtain ⟨c,hc⟩ := isUnit_iff_exists_inv.mp hb
  have h' : a*c-1 ∈ I := by
    rw [← hc,← sub_mul]
    exact Ideal.mul_mem_right _ _ (one.mp h)
  exact isUnit_of_mul_isUnit_left (Ideal.isUnit_of_sub_one_mem_jacobson_bot _
    (IsAdicComplete.le_jacobson_bot I h'))

theorem eq [IsAdicComplete I R] (h : ∀ m, Near I (m+1) a b) : a = b := by
  apply (IsHausdorff.eq_iff_smodEq (I:=I)).mpr
  intro m
  rw [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top]
  exact sub.mp ((h m).weaker (Nat.le_succ _))

end Near

/-- The equation being lifted is z² = A + B*y + L*z. Here y is the
coordinate being corrected. A' already incorporates the earlier corrections. -/
theorem correct {A A' B L y z : R}
    (hn : 1 ≤ n) (hA : Near I n A' A)
    (hB : IsUnit B) (hL : L ∈ I) (hy : y ∈ I) (hz : z ∈ I)
    (hold : Near I n (z^2) (A + B*y + L*z)) :
    ∃ y', Near I n y' y ∧ y' ∈ I ∧
      ∀ B' L' z', Near I n B' B → Near I n L' L → Near I n z' z →
      Near I (n+1) (z'^2) (A' + B'*y' + L'*z') := by
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp hB
  let t := u * (z^2-A'-L*z)
  have ht : z^2 = A' + B*t + L*z := by
    rw [show B*t = z^2-A'-L*z from by
      dsimp [t]; rw [← mul_assoc,hu,one_mul]]
    ring
  have ht' : Near I n t y := by
    rw [ht] at hold
    unfold Near at *
    simp only [map_add,hA] at hold
    have h := congrArg (fun x => Ideal.Quotient.mk (I^n) u * x)
      (add_left_cancel (add_right_cancel hold))
    have hu' : Ideal.Quotient.mk (I^n) u * Ideal.Quotient.mk (I^n) B = 1 := by
      rw [← map_mul,mul_comm,hu,map_one]
    rw [map_mul _ B t,map_mul _ B y,← mul_assoc,← mul_assoc,hu',one_mul,one_mul] at h
    exact h
  have htI : t ∈ I := Near.small.mp
    ((ht'.weaker hn).trans (Near.small.mpr hy))
  refine ⟨t,ht',htI,?_⟩
  intro B' L' z' hB' hL' hz'
  have hz'I : z' ∈ I := Near.small.mp ((hz'.weaker hn).trans (Near.small.mpr hz))
  have hs : Near I (n+1) (z'^2) (z^2) := by
    rw [pow_two,pow_two]
    exact hz'.gain hz' hz hz'I
  apply hs.trans
  rw [ht]
  exact ((Near.refl A').add (hB'.small_mul htI).symm).add
    (hL'.gain hz' hL hz'I).symm

theorem converge [IsAdicComplete I R] (f : ℕ → R)
    (h : ∀ n, Near I (n+1) (f (n+1)) (f n)) :
    ∃ x, ∀ n, Near I (n+1) x (f n) := by
  have hf : ∀ m n, m ≤ n → Near I m (f m) (f n) := by
    intro m n hn
    induction n, hn using Nat.le_induction with
    | base => exact Near.refl _
    | succ n hn ih => exact ih.trans ((h n).weaker (by omega)).symm
  have hs : ∀ m n, m ≤ n → f m ≡ f n [SMOD I ^ m • (⊤ : Submodule R R)] := by
    intro m n hn
    rw [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top]
    exact Near.sub.mp (hf _ _ hn)
  obtain ⟨x,hx⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete I R) (f:=f) @hs
  refine ⟨x,fun n => Near.trans ?_ (h n)⟩
  specialize hx (n+1)
  rw [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top] at hx
  exact (Near.sub.mpr hx).symm

theorem lift_system {ι : Type} [IsAdicComplete I R]
    (ok : ℕ → (ι → R) → Prop)
    (first : ι → R) (hfirst : ok 1 first)
    (step : ∀ n, 1 ≤ n → ∀ a, ok n a →
      ∃ b, ok (n+1) b ∧ ∀ i, Near I n (b i) (a i))
    (transfer : ∀ n, 1 ≤ n → ∀ a b, ok n a → (∀ i, Near I n (b i) (a i)) → ok n b) :
    ∃ x, ∀ n, ok (n+1) x := by
  let State := fun n : ℕ => {a // ok (n+1) a}
  have next (n : ℕ) (u : State n) :
      ∃ v : State (n+1), ∀ i, Near I (n+1) (v.val i) (u.val i) := by
    obtain ⟨b,hb,h⟩ := step _ (Nat.succ_pos n) u.val u.property
    exact ⟨⟨b,hb⟩,h⟩
  let seq : ∀ n, State n := Nat.rec ⟨first,hfirst⟩ (fun n u => (next n u).choose)
  have hn (i : ι) (n : ℕ) : Near I (n+1) ((seq (n+1)).val i) ((seq n).val i) :=
    (next n (seq n)).choose_spec i
  choose x hx using fun i => converge (fun n => (seq n).val i) (hn i)
  exact ⟨x,fun n => transfer _ (Nat.succ_pos n) _ _ (seq n).property (fun i => hx i n)⟩

end
end UnitDistance.Ihara.Adic
