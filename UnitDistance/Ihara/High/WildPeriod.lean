module

public import UnitDistance.Ihara.High.WildFamily
public import UnitDistance.Ihara.Wild.Count

@[expose] public section

/-! Bound the number of Frobenius-fixed coefficients before choosing the clock period. -/
namespace UnitDistance.Ihara.High.Wild
open UnitDistance.BinaryTower.Presentation
open UnitDistance.BinaryTower.Presentation.Cycling
  (expand Signal clock rotate undo killed period orb_weight turn)
open UnitDistance.BinaryTower.Slope.Coordinates (field param)
open UnitDistance.BinaryTower.Ramification.Compare.Transport
open UnitDistance.Ihara.High.Cycling
open UnitDistance.Ihara.Wild (projected_fixed image_card_of_width)
export UnitDistance.Ihara.Wild (depth imageBound width trunc le_depth)
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 195000
set_option maxRecDepth 3000
noncomputable section

variable {E : Type} [Field E] [Algebra k E] [CharP E 2]
    {G : Type} [Group G]

variable {K F : Type} [Field K] [Field F] [Algebra F K]
    {d L m r : ℕ} {C : Cut} {e : PowerSeries k →+* K}

/-- Uniform small-field control of every point before extension of scalars. -/
theorem signal_fixed (hl : 0 < L) (hr : L < 2^r)
    {v w : field F e (alphabet d C L r) ((d+1)*2^r) →+* E}
    (hX : e PowerSeries.X ∈ (⊥ : IntermediateField F K))
    (hs : w (param F e _ _ hX) = v (param F e _ _ hX))
    {a : Space E d C L r} {z : ℕ}
    (ha : Signal e (field F e _ _).val.toRingHom v w
      (alphabet d C L r) (tick d C L r) z a)
    (hm : 0 < m) (φ : Fiber d C L r →ₐ[k] Fiber d C m r)
    (hφ : ∀ i, φ (letters d C L (2^r) i) = letters d C m (2^r) i) :
    (Tensor.Φ _ E)^[(d+1)*2^m] (expand E φ a) = expand E φ a := by
  let x := letters d C L (2^r)
  let : CharP (D d C L (2^r)) 2 := High.Cycling.char d C _ hl
  let : CharP (D d C m (2^r)) 2 := High.Cycling.char d C _ hm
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


theorem width_le (d : ℕ) (C : Cut) (m r : ℕ) :
    Module.finrank k (Fiber d C m r) ≤ width d m := by
  let : Finite (AlgebraOf (trunc d m)) := finite_quotient _ (n:=m+1) (fun _ h => h)
  let p := project (constraints d C m (2^r))
  let f := descend (trunc d m) p (fun x hx => vanishes _ (.inl hx))
  apply LinearMap.finrank_le_finrank_of_surjective (f:=f.toLinearMap)
  intro y
  obtain ⟨x,rfl⟩ := onto (constraints d C m (2^r)) y
  exact ⟨project (trunc d m) x,rfl⟩

theorem image_card {M : Type} [Field M] [Algebra k M] [CharP M 2] (p : G →* Space M d C m r)
    (h : ∀ g, (Tensor.Φ _ M)^[(d+1)*2^m] (p g) = p g) :
    Nat.card (G ⧸ p.ker) ≤ imageBound d m :=
  image_card_of_width p (width_le d C m r) h

end
end UnitDistance.Ihara.High.Wild
