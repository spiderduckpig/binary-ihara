module

public import UnitDistance.BinaryTower.AdditiveEquation

@[expose] public section

/-!
# Separability of every scalar coordinate of the periodic solution

A concrete formal power series replaces the choice of a simultaneous
solution to a system of semilinear equations. For each filtration
degree, iteration through one period gives a single separable additive
equation over the preceding degree.
-/
namespace UnitDistance.BinaryTower.Slope.Coordinates
open PowerSeries Weights
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [CharP F 2] [CharP K 2]
    (e : PowerSeries k →+* K)
    {R : Type*} [Ring R] [CharP R 2] {W : ℕ → AddSubgroup R} {x : ℕ → R} {L N : ℕ}

def kills (W : ℕ → AddSubgroup R) (f : R →+ k) (n : ℕ) : Prop :=
  ∀ z ∈ W n, f z = 0

theorem descend (g : Weights W x) {f : R →+ k} {n : ℕ} (h : kills W f (n+1)) (i : ℕ) :
    kills W (left f (coeff (i+1) (transition x).val)) n := by
  intro z hz
  apply h
  have hc : coeff (i+1) (transition x).val ∈ W 1 := by
    by_cases he : i=0
    · rw [he,transition_first]; exact g.letters _
    exact g.anti (by decide : 1 ≤ 2) (g.transition_high _ (by omega))
  rw [Nat.add_comm]
  exact g.mul hc hz

theorem periodic_solution (hX : e X ∈ separableClosure F K)
    (h₀ : W 0 = ⊤) (hl : W (L+1) = ⊥) (hN : 0 < N) (g : Weights W x)
    (hx : ∀ i, x (i+N) = x i) (f : R →+ k) (n : ℕ) (h : kills W f n) :
    e (scalar x f) ∈ separableClosure F K := by
  induction n generalizing x f with
  | zero =>
    have hz : scalar x f = 0 := by
      ext b
      rw [scalar,coeff_mk,map_zero]
      exact h _ (by rw [h₀]; trivial)
    rw [hz,map_zero]
    exact zero_mem _
  | succ n ih =>
    let E := separableClosure F K
    let a (i : ℕ) := e (scalar (shiftLetters x i) f)
    have hu : a 0 - a N^(2^N) ∈ E := by
      apply telescope E a _ N
      intro i
      let y := shiftLetters x i
      have hy : advance y = shiftLetters x (i+1) := by
        funext j
        simp only [advance,y,shiftLetters]
        congr 1; omega
      have gy : Weights W y := g.shifted i
      have ht (j : ℕ) : advance y (j+N) = advance y j := by
        rw [hy,shiftLetters,shiftLetters,show j+N+(i+1)=j+(i+1)+N by omega,hx]
      change e (scalar y f) - e (scalar (shiftLetters x (i+1)) f)^2 ∈ E
      rw [← hy,← map_pow,← map_sub,linear_step y f (fun j hj => gy.polynomial h₀ hl hj),map_sum]
      apply sum_mem
      intro j _
      rw [part,map_mul,map_pow,map_pow]
      exact mul_mem (pow_mem hX _) (pow_mem (ih gy.next ht _ (descend gy h j)) _)
    have hn : shiftLetters x N = x := funext hx
    have ha : a N = e (scalar x f) := by unfold a; rw [hn]
    rw [ha] at hu
    exact additive_separable hN hu

theorem separable (hX : e X ∈ separableClosure F K)
    (h₀ : W 0 = ⊤) (hl : W (L+1) = ⊥) (hN : 0 < N) (g : Weights W x)
    (hx : ∀ i, x (i+N) = x i) (f : R →+ k) :
    IsSeparable F (e (scalar x f)) := by
  apply mem_separableClosure_iff.mp
  exact periodic_solution e hX h₀ hl hN g hx f (L+1)
    (fun z hz => by rw [hl,AddSubgroup.mem_bot] at hz; rw [hz,map_zero])

end
end UnitDistance.BinaryTower.Slope.Coordinates
