module

public import UnitDistance.BinaryTower.CyclingPartial
public import UnitDistance.BinaryTower.CyclingFirst

@[expose] public section

/-! Read the additive root at the short period and identify every first-order solution ratio by its translation. -/
namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open scoped TensorProduct Classical
open Slope Slope.Weights Slope.Fusion Module Finset
noncomputable section
open Slope.Coordinates Slope.Coordinates.Fuse

variable {R : Type} [Ring R] [Algebra k R] [Finite R] [CharP R 2]
    {F K M B : Type} [Field F] [Field K] [Algebra F K] [Field M] [Algebra k M]
    [CharP M 2] [Field B] [Algebra B M]
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {N L m : ℕ} {f : ℕ → R →+ k}

omit [Algebra k R] [Finite R] in
theorem seed_root [CharP K 2] (e : PowerSeries k →+* K)
    (hN : 0 < N) (hx : ∀ j, x (j+N) = x j)
    (hX : e PowerSeries.X ∈ (⊥ : IntermediateField F K))
    (g : Weights W x) (h : Slope.Coordinates.Dual W x m f) (hm : 0 < m) :
    (coord F e hN hx (f 0))^(2^m) + coord F e hN hx (f 0) = param F e x N hX := by
  let y := coord F e hN hx (f 0)
  have hy : y - y^(2^m) = param F e x N hX := by
    have he := short_period g (h.kills 0 hm)
      (fun j hj => by rw [h.letters 0 hm,Nat.mod_eq_of_lt hj]) hm
      (fun j => by rw [h.letters 0 hm,h.letters 0 hm,Nat.add_mod_right])
    apply Subtype.ext
    change e (Slope.Coordinates.scalar x (f 0)) - e (Slope.Coordinates.scalar x (f 0))^(2^m) = e PowerSeries.X
    rw [← map_pow,← map_sub,he]
  rw [← hy,sub_eq_add_neg,neg_eq_of_add_eq_zero_left (CharTwo.add_self_eq_zero (y^(2^m))),add_comm]

theorem seed (B : Type) [Field B] [Algebra B M]
    (e : PowerSeries k →+* K) (hN : 0 < N) (hx : ∀ j, x (j+N) = x j)
    (v : field F e x N →+* M)
    (g : Weights W x) (hl : W (L+1) = ⊥)
    (h : Slope.Coordinates.Dual W x m f) (hm : 0 < m)
    (ht : ∀ l : R →+ k, Slope.Coordinates.kills W l 2 → ∀ i, l (x (i%m)) = l (x i)) :
    let Y := v (coord F e hN hx (f 0))
      ∀ (σ : Gal(M/B)) (a : Ext M R),
        Ratio e (field F e x N).val.toRingHom v (conjugated e v σ) x a →
        a-1 - (∑ i : Fin m, (σ Y - Y)^(2^i.val) • coeR M R (x i.val)) ∈
          extSpace M (coeR M R).toRingHom (W 2) := by
  intro Y
  let y := coord F e hN hx (f 0)
  have hs (i : Fin m) : coord F e hN hx (f i.val) = y^(2^i.val) := by
    apply Subtype.ext
    change e (Slope.Coordinates.scalar x (f i.val)) = e (Slope.Coordinates.scalar x (f 0))^(2^i.val)
    rw [successors g h i.isLt,map_pow]
  intro σ a ha
  let w := conjugated e v σ
  obtain ⟨p,hp,_,he⟩ := ha
  have hp' : p = readAt F e hN hx 0 := unique_rep hp (Fuse.original e hN hx)
  subst p
  let ι := (coeR M R).toRingHom
  have hdiff := difference_short (basis R) ι e hN hx v w g h hm ht
  have hh := ratio_error ι g hl
    (solution_mem (basis R) ι e hN hx v g 0)
    (solution_mem (basis R) ι e hN hx w g 0) (r:=a) he hdiff
  have hq (i : Fin m) : (point e hN hx w 0 - point e hN hx v 0) (f i.val) =
      (σ (v y) - v y)^(2^i.val) := by
    rw [AddMonoidHom.sub_apply,point_zero,point_zero,hs,map_pow,map_pow,
      sub_pow_char_pow (p:=2) (n:=i.val)]
    rfl
  simp_rw [hq] at hh
  exact hh

end

end UnitDistance.BinaryTower.Presentation.Cycling
