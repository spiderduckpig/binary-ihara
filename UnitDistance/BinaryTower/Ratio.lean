module

public import UnitDistance.BinaryTower.LinearDifference

@[expose] public section

/-! A change of solution has coefficients fixed after a full period
of Frobenius. Its deviation from the identity is the linear translation
modulo the second filtration space. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates
open PowerSeries Weights Finset IntermediateField
set_option autoImplicit false
set_option maxHeartbeats 470000
noncomputable section

variable {R : Type*} [Ring R] {I : Type*} [Fintype I] {M A : Type*} [Field M]
    [Ring A] [Algebra M A] (b : Frame I R) (ι : R →+* A)
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {L N : ℕ}

theorem ext_anti {U V : AddSubgroup R} (h : U ≤ V) :
    extSpace M ι U ≤ extSpace M ι V :=
  Submodule.span_mono (Set.image_mono h)

theorem undo (g : Weights W x) (hl : W (L+1) = ⊥)
    {u v : A} (hu : u ∈ extSpace M ι (W 1))
    (hv : v + u*v ∈ extSpace M ι (W 1)) : v ∈ extSpace M ι (W 1) := by
  obtain ⟨n,hn⟩ := ext_nil ι g hl hu
  have he : u^n * v = 0 := by rw [hn,zero_mul]
  clear hn
  induction n generalizing v with
  | zero =>
    rw [pow_zero,one_mul] at he
    simp [he]
  | succ n ih =>
    rw [pow_succ,mul_assoc] at he
    have hx := ext_anti ι (g.anti (by decide : 1 ≤ 1+1)) (ext_mul ι g hu hv)
    rw [mul_add] at hx
    simpa only [add_sub_cancel_right] using Submodule.sub_mem _ hv (ih hx he)

theorem ratio_mem (g : Weights W x) (hl : W (L+1) = ⊥)
    {Y Z r : A} (hy : Y-1 ∈ extSpace M ι (W 1)) (hz : Z-1 ∈ extSpace M ι (W 1))
    (hr : Y*r = Z) : r-1 ∈ extSpace M ι (W 1) := by
  apply undo ι g hl hy
  rw [sub_mul,one_mul,add_sub_cancel,mul_sub,mul_one,hr]
  simpa using Submodule.sub_mem _ hz hy

theorem cancel_ratio {Y Z r : A} (hr : Y*r = Z) (u : A) :
    Z - Y - u - (Y - 1)*(r - 1) = r - 1 - u := by
  rw [sub_mul,one_mul,mul_sub,mul_one,hr]
  abel

theorem ratio_error (g : Weights W x) (hl : W (L+1) = ⊥)
    {Y Z r u : A} (hy : Y-1 ∈ extSpace M ι (W 1)) (hz : Z-1 ∈ extSpace M ι (W 1))
    (hr : Y*r = Z) (hh : Z - Y - u ∈ extSpace M ι (W 2)) :
    r - 1 - u ∈ extSpace M ι (W 2) := by
  rw [← cancel_ratio hr]
  have hq := ratio_mem ι g hl hy hz hr
  have ht := ext_mul ι g (i:=1) (j:=1) hy hq
  rw [show 1+1 = (2:ℕ) by decide] at ht
  exact (extSpace M ι (W 2)).sub_mem hh ht

theorem ratio_step (Φ : A →+* A) {y z y' z' h r r' : A} (hu : IsUnit y)
    (hy : y = h * Φ y') (hz : z = h * Φ z')
    (ha : y*r = z) (ha' : y'*r' = z') : r = Φ r' := by
  apply hu.mul_left_cancel
  rw [ha,hy,hz,mul_assoc,← map_mul,ha']

variable [CharP R 2] [CharP M 2] {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K]
    (e : PowerSeries k →+* K) (hN : 0 < N) (hx : ∀ i, x (i+N) = x i)
    (v w : field F e x N →+* M)

theorem linear_ratio (g : Weights W x) (hl : W (L+1) = ⊥)
    {f : ℕ → R →+ k} (h : Dual W x N f)
    {r : A} (hr : solution b ι e hN hx v 0 * r = solution b ι e hN hx w 0) :
    let q := point e hN hx w 0 - point e hN hx v 0
    r - 1 - ∑ i : Fin N, q (f i.val) • ι (x i.val) ∈ extSpace M ι (W 2) :=
  ratio_error ι g hl (solution_mem b ι e hN hx v g 0) (solution_mem b ι e hN hx w g 0) hr
    (difference b ι e hN hx v w g h)

theorem constant_ratio (g : Weights W x) (h₀ : W 0 = ⊤) (hl : W (L+1) = ⊥)
    {Φ : A →+* A} (hΦ : Squares (M:=M) ι Φ) (hX : e X ∈ (⊥ : IntermediateField F K))
    (hs : w (param F e x N hX) = v (param F e x N hX))
    (r : ℕ → A) (hr : ∀ j, solution b ι e hN hx v j * r j = solution b ι e hN hx w j) :
    (∀ j, r j = Φ (r (j+1))) ∧ ∀ j, r (j+N) = r j := by
  constructor
  · intro j
    have hw := solution_eq b ι Φ e hN hx w hΦ hX h₀ hl g j
    rw [hs] at hw
    exact ratio_step Φ (solution_unit b ι e hN hx v g hl j)
      (solution_eq b ι Φ e hN hx v hΦ hX h₀ hl g j) hw (hr j) (hr (j+1))
  · intro j
    apply (solution_unit b ι e hN hx v g hl (j+N)).mul_left_cancel
    rw [hr,solution_period,solution_period,hr]

end
end UnitDistance.BinaryTower.Slope.Coordinates
