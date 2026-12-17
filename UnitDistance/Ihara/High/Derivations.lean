module

public import UnitDistance.Ihara.High.Cut
public import UnitDistance.Ihara.Fox.Rank
public import UnitDistance.Ihara.Induction.Comparison
public import UnitDistance.Ihara.Ranks.HighColumns

@[expose] public section

/-!
# Weighted derivations for the higher cuts

The price and evaluation point are parameters. The only input about the chosen finite set of
labels is that it enumerates precisely the relations to the given depth.
-/

namespace UnitDistance.Ihara.High
open UnitDistance.BinaryTower.Presentation GroupAugmentation Ranks
open _root_.Ihara (mass mass_add mass_scale)
open scoped Classical TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

/-- Compare any family of lifted columns to the actual relations. It suffices
to know the row equality when the given letters satisfy the relations. -/
theorem derivations_of_rows {τ : ℚ} (ht : 0 < τ) (hlt : τ < 1)
    {k P B ι : Type} {J : Type*} [Field k] [Algebra (ZMod 2) k]
    [Group P] [Finite P] [Ring B] [Algebra k B] [Algebra (ZMod 2) B]
    [FiniteDimensional k B] [Fintype ι] {F : ℕ → Submodule k B} {m : ℕ}
    (Q : Set (Free ι)) (ε : (k ⊗[ZMod 2] AlgebraOf Q) →ₐ[k] k)
    (φ : (k ⊗[ZMod 2] AlgebraOf Q) →ₐ[k] B)
    (hε : ∀ i, ε ((1 : k) ⊗ₜ[ZMod 2] gen Q i) = 0)
    (x : ι → B) (hx : ∀ i, φ ((1 : k) ⊗ₜ[ZMod 2] gen Q i) = x i)
    (ρ : A k P →ₐ[k] B) (hF : Filtered F)
    (hρ : ∀ n, ∀ a ∈ power k P n, ρ a ∈ F n)
    (hH : power k P m = ⊥) (hB : F m = ⊥)
    (b : J → ι → A k P)
    (hrows : (∀ p ∈ Q, eval x p = 0) →
      (⨆ p ∈ Q, row k (Ranks.D x p)) = ⨆ j, row k (ρ ∘ b j))
    {c : ℚ} (hc : cost (power k P) (⨆ j, row k (b j)) τ m ≤
      c * hilbert (power k P) τ m) :
    ((Fintype.card ι : ℚ) * τ - c) * hilbert F τ m ≤
      mass τ m (fun n => (Module.finrank k (Fox.Der ε φ F n) : ℚ)) := by
  have h0 (p) (hp : p ∈ Q) : eval x p = 0 := by
    rw [← Fox.eval_image Q φ x hx p,Fox.embed_zero (k:=k) Q hp,map_zero]
  have hmass := congrArg (mass τ m) (funext (Fox.rank_eq Q ε φ F hF hε x hx))
  have hs : mass τ m (Ranks.size F) = τ * hilbert F τ m := by
    rw [hilbert,mul_div_cancel₀ _ ht.ne']
  rw [mass_add,hrows h0,mass_scale,hs,← mul_assoc] at hmass
  rw [sub_mul,sub_le_iff_le_add,← hmass]
  exact add_le_add le_rfl (Induction.transfer ρ hF hρ hH hB ht hlt.le b hc)

/-- The price of all translated rows in the group algebra at precision L
bounds the loss of derivations of the cyclic algebra at precision N. -/
theorem derivations {τ : ℚ} (ht : 0 < τ) (hlt : τ < 1)
    {k P B : Type} [Field k] [Algebra (ZMod 2) k] [CharP k 2] [Group P] [Finite P]
    [Ring B] [Algebra k B] [Algebra (ZMod 2) B] [FiniteDimensional k B]
    {d N L r m : ℕ} {C : Cut} {R : ℚ} {S : Finset (ℕ × ℕ)} {z : Fin (d+2) → A k P}
    {F : ℕ → Submodule k B}
    (ε : High.Cycling.Space k d C N r →ₐ[k] k) (φ : High.Cycling.Space k d C N r →ₐ[k] B)
    (hε : ∀ i, ε (High.Cycling.singleLetter k d C N r i) = 0)
    (ρ : A k P →ₐ[k] B)
    (hz : ∀ i, ρ (z i) = φ (High.Cycling.singleLetter k d C N r i))
    (hF : Filtered F) (hρ : ∀ n, ∀ a ∈ power k P n, ρ a ∈ F n)
    (hH : power k P m = ⊥) (hB : F m = ⊥) (hn : F N = ⊥)
    (hx : ∀ i, z i ∈ power k P 1)
    (hL : N ≤ L) (hr : L < 2^r)
    (hS : ∀ j m, (j,m) ∈ S ↔ High.label C L j m)
    (hc : Ranks.cost (power k P)
      (⨆ c : Fin (d+1) × ↥S, Ranks.row k (Ranks.column d L r z c))
      τ m ≤ (((d+1:ℕ) : ℚ) * R) * Ranks.hilbert (power k P) τ m) :
    (((d+2:ℕ) : ℚ) * τ - ((d+1:ℕ) : ℚ) * R) * Ranks.hilbert F τ m ≤
      _root_.Ihara.mass τ m (fun n => (Module.finrank k (Fox.Der ε φ F n) : ℚ)) := by
  let x := fun i => φ (High.Cycling.singleLetter k d C N r i)
  have hxF (i) : x i ∈ F 1 := by
    change φ (High.Cycling.singleLetter k d C N r i) ∈ F 1
    rw [← hz i]
    exact hρ 1 _ (hx i)
  have h := derivations_of_rows ht hlt (High.Cycling.constraints d C N (2^r)) ε φ hε x
    (fun _ => rfl) ρ hF hρ hH hB (Ranks.column d L r z (S:=S))
    (fun h0 => High.image_rows ρ hz hF hn hxF hL hr h0 hS) hc
  rw [Fintype.card_fin] at h
  exact h

end
end UnitDistance.Ihara.High
