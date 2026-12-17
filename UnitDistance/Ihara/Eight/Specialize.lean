module

public import UnitDistance.Ihara.Eight.ChainRule
public import UnitDistance.Ihara.Eight.Shift
public import UnitDistance.Ihara.Eight.Wide
public import UnitDistance.Ihara.Three.WideColumns

@[expose] public section

/-!
# Specialization of finitely many translated derivative rows

Moving up one period conjugates the independent coefficients. The
reversed orbit puts the forward clock on the left. Folding a row above
the cut also contributes this left clock, so the right correction in
`U` makes every shifted copy specialize to the same row.
-/

namespace UnitDistance.Ihara.Eight
open Three (Flag constraints)
open Three.Operators Ranks MulOpposite
open UnitDistance.BinaryTower.Presentation (eval)
open UnitDistance.BinaryTower.Presentation.Cycling (clock orbit turn rotate)
set_option autoImplicit false
noncomputable section

variable {K B : Type} [Field K] [Ring B] [Algebra K B] [Algebra (ZMod 2) B]
    {F : Flag K B} {L r i v : ℕ} {x : Fin 8 → B}

variable (hf : Filtered F) (hl : F L = ⊥) (hx : ∀ j, x j ∈ F 1) (hr : L < 2^r)
    (h0 : ∀ p ∈ constraints 6 cut L (2^r), eval x p = 0)

include hf hl hx hr

private theorem wideD_turn (i v j : ℕ) :
    wideD (fun n => revOrbit r x (7+n)) i v j =
      clock x * (wideD (revOrbit r x) i v j * clock x ^ (2^r-1)) := by
  let y := fun j => op (x j)
  have hy : unop (clock y) = clock x := by simp [clock,y]
  have hc : clock y ^ (2^r) = 1 := by
    apply unop_injective
    rw [unop_pow,hy,unop_one,clock_period hf hl hx hr]
  have hp : 0 < 2^r := by positivity
  let f := RingHom.unop (rotate hp hc)
  have he : (fun n => revOrbit r x (7+n)) = f ∘ revOrbit r x := by
    funext n
    rw [Nat.add_comm 7 n]
    exact congrArg unop (turn hp hc n)
  rw [he,wideD,map_D,Function.comp_apply]
  change unop (clock y ^ (2^r-1) * op (wideD (revOrbit r x) i v j) * clock y) = _
  rw [unop_mul,unop_mul,unop_pow,unop_op,hy]

private theorem wideD_step (hv : 2^L ∣ v) (i : ℕ) :
    wideD (revOrbit r x) (7+i) (2^7*v) =
      clock x • U r x (wideD (revOrbit r x) i v) := by
  have hy (j : ℕ) : revOrbit r x j ∈ F 1 := by
    rw [← eval_revOrbit]
    exact hf.eval_mem hx (orbit_free r j)
  funext j
  rw [wideD_shift_apply hf hl hy hv,Pi.smul_apply,smul_eq_mul,U_apply]
  rcases lt_or_ge j 7 with hj | hj
  · rw [ite_eq_left hj,ite_eq_right hj.not_ge,mul_zero]
  rw [ite_eq_right hj.not_gt,ite_eq_left hj,wideD_turn hf hl hx hr]

/-- Simultaneous scaling of the top and weight by a whole number of
periods gives a shifted row with a known left factor. -/
theorem wideD_shift (hv : 2^L ∣ v) (i p : ℕ) :
    wideD (revOrbit r x) (7*p+i) (2^(7*p)*v) =
      clock x ^ p • (U r x ^ p) (wideD (revOrbit r x) i v) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hd := dvd_mul_of_dvd_right hv (2^(7*p))
    rw [show 7*(p+1) = 7+7*p by omega,Nat.add_assoc,pow_add,mul_assoc,
      wideD_step hf hl hx hr hd,ih,map_smul,← mul_smul,pow_succ',pow_succ' (U r x),
      Module.End.mul_apply]

private theorem cancel_clock (p : ℕ) :
    (clock x ^ (2^r-1)) ^ p * clock x ^ p = 1 := by
  rw [← pow_mul,← pow_add,← Nat.succ_mul,show (2^r-1 : ℕ).succ = 2^r by omega,
    pow_mul,clock_period hf hl hx hr,one_pow]

/-- The corrected shift of a derivative is a left multiple of a row at
the translated position. -/
theorem U_pow_wideD (hv : 2^L ∣ v) (i p : ℕ) :
    (U r x ^ p) (wideD (revOrbit r x) i v) =
      (clock x ^ (2^r-1)) ^ p • wideD (revOrbit r x) (7*p+i) (2^(7*p)*v) := by
  rw [wideD_shift hf hl hx hr hv,← mul_smul,cancel_clock hf hl hx hr,one_smul]

include h0

/-- The folded derivative has the same left clock as the independent row
whenever the original equation is above the cut. -/
theorem Δ_shift (hi : L ≤ i) (hv : 2^L ∣ v) (ha : cut.a*2^i < cut.b*v) (p : ℕ) :
    Δ r x (2^(7*p+i)) (2^(7*p)*v) = clock x ^ p • Δ r x (2^i) v := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨m,rfl⟩ := hv
  have hm : cut.a*2^j < cut.b*m := by
    rw [pow_add,mul_left_comm cut.a,mul_left_comm cut.b] at ha
    exact (Nat.mul_lt_mul_left (by positivity : 0 < 2^L)).mp ha
  have hp : 0 < m := by
    by_contra! hn
    rw [show m = 0 by omega,mul_zero] at hm
    omega
  have he : 2^(7*p)*(2^L*m) = m*2^(L+(0+p*(6+1))) := by
    rw [show L+(0+p*(6+1)) = 7*p+L by omega,pow_add]
    ac_rfl
  rw [show 7*p+(L+j) = L+(0+p*(6+1))+j by omega,he,mul_comm (2^L) m,
    Δ_adapt hf hl hx hp (0+p*(6+1)),translate_above_shift hf hl hx hr h0 hm 0 p,
    ← Δ_adapt hf hl hx hp 0,Nat.add_zero L]

/-- One filtered specialization works simultaneously for every row in a
finite rectangle and every shift through period `P`. -/
theorem specialize_shift (M V P : ℕ) :
    ∃ ℓ : (ℕ → B) →ₗ[B] (Fin 8 → B),
      (∀ i ≤ M, ∀ v ≤ V, L ≤ i → 2^L ∣ v → cut.a*2^i < cut.b*v → ∀ p ≤ P,
        ℓ ((U r x ^ p) (wideD (revOrbit r x) i v)) = Δ r x (2^i) v) ∧
      (∀ n, ∀ b ∈ Ranks.W F n, ℓ b ∈ Ranks.W F n) := by
  obtain ⟨ℓ,he,hℓ⟩ := specialize hf r x (7*P+M) (2^(7*P)*V)
  refine ⟨ℓ,?_,hℓ⟩
  intro i hi v hv hli hd ha p hp
  have h₁ := Nat.mul_le_mul_left 7 hp
  have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) h₁
  rw [U_pow_wideD hf hl hx hr hd,map_smul,
    he _ (Nat.add_le_add h₁ hi) _ (Nat.mul_le_mul h₂ hv),Δ_shift hf hl hx hr h0 hli hd ha,
    ← mul_smul,cancel_clock hf hl hx hr,one_smul]

end
end UnitDistance.Ihara.Eight
