module

public import UnitDistance.Ihara.Wild.Family

@[expose] public section

/-!
# A small constant field at every truncation

Although the clock at the deepest truncation can have very large
order, at depth m its order divides 2^m. Conjugation by a single
clock step acts by the residue Frobenius on Galois matrices. Thus
the coefficient field needed for the image at depth m depends on m
and the residue degree alone.
-/

namespace UnitDistance.Ihara.Wild
open UnitDistance.BinaryTower
open Presentation Presentation.Cycling Slope Slope.Coordinates Slope.Coordinates.Fuse
open Ramification.Compare.Transport
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 195000
set_option Elab.async false
set_option maxRecDepth 3000
noncomputable section

variable {R S : Type} [Ring R] [Algebra Presentation.k R] [Ring S] [Algebra Presentation.k S]
    {E M : Type} [Field E] [Algebra Presentation.k E] [CharP E 2]
    [Field M] [Algebra Presentation.k M] [CharP M 2]

theorem expand_iterate (φ : R →ₐ[Presentation.k] S) (n : ℕ) (x : Ext E R) :
    expand E φ ((Tensor.Φ R E)^[n] x) = (Tensor.Φ S E)^[n] (expand E φ x) := by
  have hf (y : Ext E R) :
      expand E φ (Tensor.Φ R E y) = Tensor.Φ S E (expand E φ y) := by
    induction y using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add y z hy hz => rw [map_add,map_add,hy,hz,map_add,map_add]
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',hf,ih,Function.iterate_succ_apply']

theorem change_iterate (j : E →+* M) (n : ℕ) (x : Ext E R) :
    change j R ((Tensor.Φ R E)^[n] x) = (Tensor.Φ R M)^[n] (change j R x) := by
  have hf (y : Ext E R) :
      change j R (Tensor.Φ R E y) = Tensor.Φ R M (change j R y) := by
    induction y using TensorProduct.inductionOn with
    | tmul a b =>
      change j (a^2) ⊗ₜ[Presentation.k] b = ((j a)^2) ⊗ₜ[Presentation.k] b
      rw [map_pow]
    | add y z hy hz => rw [map_add,map_add,hy,hz,map_add,map_add]
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',hf,ih,Function.iterate_succ_apply']

section
variable {K F : Type} [Field K] [Field F] [Algebra F K]
    {d L m r : ℕ} {C : Cut} {e : PowerSeries Presentation.k →+* K}

/-- The equation for the change of fundamental solution, projected to a
truncation at which the clock returns to its initial value. -/
theorem projected_fixed [Finite R] [CharP R 2] {W : ℕ → AddSubgroup R}
    {x : ℕ → R} {N f : ℕ} (hN : 0 < N) (hx : ∀ i, x (i+N) = x i)
    {v w : field F e x N →+* E} (g : Weights W x)
    (h₀ : W 0 = ⊤) (hl : W (L+1) = ⊥)
    (hX : e PowerSeries.X ∈ (⊥ : IntermediateField F K))
    (hs : w (param F e x N hX) = v (param F e x N hX))
    (τ : R →+* R) (hτ : ∀ i, x (i+f) = τ (x i))
    (u : R) (hu : ∀ t, u * τ t = t * u)
    {a : Ext E R} {z : ℕ}
    (ha : Signal e (field F e x N).val.toRingHom v w x u z a)
    (φ : R →ₐ[Presentation.k] S) (hp : (φ u)^m = 1) :
    (Tensor.Φ S E)^[f*m] (expand E φ a) = expand E φ a := by
  let b := basis R
  let ι := (coeR E R).toRingHom
  let Φ := Tensor.Φ R E
  let Y := solution b ι e hN hx v
  let Z := solution b ι e hN hx w
  have hy (j : ℕ) : IsUnit (Y j) := solution_unit b ι e hN hx v g hl j
  have he (j : ℕ) : ∃ t, Y j * t = Z j :=
    (IsUnit.isUnit_iff_mulLeft_bijective.mp (hy j)).2 (Z j)
  choose t ht using he
  have sq : Squares (M:=E) ι Φ := by
    intro a r
    change Φ (a • coeR E R r) = a^2 • coeR E R r
    rw [← single,← single]
    rfl
  have hq := constant_ratio b ι e hN hx v w g h₀ hl sq hX hs t ht
  have hrow (r : R) : ι u * ι (τ r) = ι r * ι u := by rw [← map_mul,← map_mul,hu]
  have gen : Φ (ι u) = ι u := by simpa using sq 1 u
  have heq : a = t 0 * (ι u)^z := ha.unique
    ⟨t 0,⟨readAt F e hN hx 0,Fuse.original e hN hx,hy 0,ht 0⟩,rfl⟩
  have hh := conjugate_power hq.1 gen
    (moved_ratio b ι e hN hx v w g hl τ hτ hrow t ht) m
  have hv := congrArg (expand E φ) hh
  have hpow : expand E φ (ι u ^ m) = 1 := by
    rw [map_pow,show expand E φ (ι u) = coeR E S (φ u) from rfl,← map_pow,hp,map_one]
  rw [map_mul,map_mul,hpow,mul_one,one_mul] at hv
  rw [heq,← expand_iterate,Cross.iterate_mul,
    Function.iterate_fixed (show Φ (ι u ^ z) = ι u ^ z by rw [map_pow,gen]),
    map_mul,map_mul]
  exact congrArg (· * _) hv.symm

/-- Uniform small-field control of every point before extension of scalars. -/
theorem signal_fixed (hl : 0 < L) (hr : L < 2^r)
    {v w : field F e (alphabet d C L r) ((d+1)*2^r) →+* E}
    (hX : e PowerSeries.X ∈ (⊥ : IntermediateField F K))
    (hs : w (param F e _ _ hX) = v (param F e _ _ hX))
    {a : Space E d C L r} {z : ℕ}
    (ha : Signal e (field F e _ _).val.toRingHom v w
      (alphabet d C L r) (tick d C L r) z a)
    (hm : 0 < m) (φ : Fiber d C L r →ₐ[Presentation.k] Fiber d C m r)
    (hφ : ∀ i, φ (letters d C L (2^r) i) = letters d C m (2^r) i) :
    (Tensor.Φ _ E)^[(d+1)*2^m] (expand E φ a) = expand E φ a := by
  let x := letters d C L (2^r)
  let : CharP (D d C L (2^r)) 2 := Cycling.char d C _ hl
  let : CharP (D d C m (2^r)) 2 := Cycling.char d C _ hm
  have hp : 0 < 2^r := by positivity
  have hu := unit_pow d C hl hr
  have ht : ∀ a, clock x * rotate hp hu a = a * clock x := by
    intro a
    change clock x * (clock x ^ (2^r-1)*a*clock x) = _
    rw [← mul_assoc,← mul_assoc,(undo hp hu).1,one_mul]
  have he : (level x 0).toAddSubgroup = ⊤ := by rw [whole]; rfl
  have hc : (level x (L+1)).toAddSubgroup = ⊥ := by
    rw [show level x (L+1) = ⊥ from terminal _ _ _ _]; rfl
  have hclock : φ (tick d C L r) = tick d C m r := by
    rw [tick,clock,map_add,map_one,hφ]; rfl
  have hpow : (φ (tick d C L r)) ^ (2^m) = 1 := by
    rw [hclock]
    exact killed (letters d C m (2^r)) (terminal d C m (2^r))
      (Nat.lt_two_pow_self : m < 2^m)
  exact projected_fixed (by positivity : 0 < (d+1)*2^r) (period hu)
    (orb_weight x (2^r)) he hc hX hs (rotate hp hu) (turn hp hu) (tick d C L r) ht ha φ hpow

end
end
end UnitDistance.Ihara.Wild
