module

public import UnitDistance.Ihara.High.CycleMerge
public import UnitDistance.Ihara.High.FusionAction
public import UnitDistance.BinaryTower.CyclingSignal

@[expose] public section

/-!
# Tensor identities for the specialized ratio and signal

The ratio uses the original coefficient frame. Fusion identifies its
two commuting copies and the product clock then gives the same formula
for the signal.
-/
namespace UnitDistance.Ihara.High.Cycling
open UnitDistance.BinaryTower.Presentation
open UnitDistance.BinaryTower.Presentation.Cycling
  (Ext Ratio Signal inL inR apart expand place place_map basis coeR commutes)
open UnitDistance.BinaryTower.Slope (Weights)
open UnitDistance.BinaryTower.Slope.Coordinates.Fuse
open UnitDistance.BinaryTower.Slope.Fusion (merge separated)
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
noncomputable section

variable {R S : Type} [Ring R] [Algebra k R] [Finite R] [Ring S] [Algebra k S] [Finite S]
    {K T M : Type} [Field K] [Field T] [Field M] [Algebra k M]
    {e : PowerSeries k →+* K} {i : T →+* K} {v w : T →+* M}
    {x : ℕ → R} {t : Ext M R}

variable [CharP T 2] [CharP (R ⊗[k] R) 2] [Finite (R ⊗[k] R)]
    {C : High.Cut} {L N : ℕ} {W : ℕ → AddSubgroup (R ⊗[k] R)}

theorem ratio_tensor (h : Ratio e i v w x t)
    (hx : Anchors C x L) (hx' : ∀ j, x (j+N) = x j)
    (g : Weights W (inL R ∘ x)) (g' : Weights W (inR R ∘ x))
    (h₀ : W 0 = ⊤) (hn : W (L+1) = ⊥)
    {a : T} (ha : i a = e PowerSeries.X) (hw : v a = w a)
    {z : Ext M (R ⊗[k] R)}
    (hz : Ratio e i v w (merge L N (inL R ∘ x) (inR R ∘ x)) z) :
    z = expand M (inL R) t * expand M (inR R) t := by
  obtain ⟨p,hp,hu,ht⟩ := h
  obtain ⟨r,hr,_,he⟩ := hz
  have sep := separated (inL R).toRingHom (inR R).toRingHom apart x x
  have hs (φ : R →ₐ[k] R ⊗[k] R) := transfer_rep φ.toRingHom p hp
  have hh (φ : R →ₐ[k] R ⊗[k] R) :
      place v (transfer φ.toRingHom p) * expand M φ t =
        place w (transfer φ.toRingHom p) := by
    rw [← place_map,← place_map,← map_mul,ht]
  have hi (φ : R →ₐ[k] R ⊗[k] R) : IsUnit (place v (transfer φ.toRingHom p)) := by
    rw [← place_map]
    exact hu.map (expand M φ)
  refine High.Fusion.multiply (basis _) (coeR M _).toRingHom e i v sep
    (also (inL R).toRingHom hx) (also (inR R).toRingHom hx) g g' hn
    (fun j => congrArg (inL R) (hx' j)) (fun j => congrArg (inR R) (hx' j)) h₀ ha
    (hs _) (hs _) hr hw (hi _) (hi _) (hh _) (hh _) he ?_
  change place v (transfer (inR R).toRingHom p) * _ =
    _ * place v (transfer (inR R).toRingHom p)
  rw [← place_map]
  exact (commutes t (place v p)).symm.eq

variable {b : R} {n : ℕ}

theorem signal_diagonal (h : Signal e i v w x b n t)
    (hx : Anchors C x L) (hx' : ∀ j, x (j+N) = x j)
    (g : Weights W (inL R ∘ x)) (g' : Weights W (inR R ∘ x))
    (h₀ : W 0 = ⊤) (hn : W (L+1) = ⊥)
    {a : T} (ha : i a = e PowerSeries.X) (hw : v a = w a)
    {y : ℕ → S} {c : S} {s : Ext M S} (hs : Signal e i v w y c n s)
    (δ : S →ₐ[k] R ⊗[k] R)
    (hy : δ ∘ y = merge L N (inL R ∘ x) (inR R ∘ x))
    (hc : δ c = inL R b * inR R b) :
    expand M δ s = expand M (inL R) t * expand M (inR R) t := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨z,hz,he⟩ := hs.map δ
  rw [hy] at hz
  rw [he,hc,ratio_tensor hp hx hx' g g' h₀ hn ha hw hz,map_mul]
  let l := expand M (inL R)
  let r := expand M (inR R)
  let q := coeR M R b
  change l p * r p * (l q * r q)^n = l (p*q^n) * r (p*q^n)
  have hn' : Commute (l q) (r q) := commutes q q
  have hp' : Commute (l (q^n)) (r p) := commutes _ _
  rw [hn'.mul_pow,← map_pow l q n,← map_pow r q n,map_mul l,map_mul r]
  rw [mul_assoc,← mul_assoc (r p),← hp'.eq,mul_assoc,mul_assoc]

end
end UnitDistance.Ihara.High.Cycling
