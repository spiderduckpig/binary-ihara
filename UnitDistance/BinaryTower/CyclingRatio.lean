module

public import UnitDistance.BinaryTower.CyclingExtend

@[expose] public section

/-! Detect and transport ratios without changing the large splitting field. All coordinates can be pulled back from the largest precision. -/
namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open scoped TensorProduct Classical
open Slope Slope.Weights Slope.Fusion Module Finset
noncomputable section
open Slope.Coordinates (Frame frame)
open Slope.Coordinates.Fuse
variable {R S : Type} [Ring R] [Algebra k R] [Finite R] [Ring S] [Algebra k S] [Finite S]
    {K T M : Type} [Field K] [Field T] [Field M] [Algebra k M]
    {e : PowerSeries k →+* K} {i : T →+* K} {v w : T →+* M}
    {x : ℕ → R} {t u : Ext M R}

def basis (R : Type) [Ring R] [Algebra k R] [Finite R] :
    Frame (Fin (finrank k R)) R := frame (Module.finBasis k R)

def place (v : T →+* M) (p : (R →+ k) →+ T) :=
  image (basis R) (coeR M R).toRingHom v p

def Ratio (e : PowerSeries k →+* K) (i : T →+* K) (v w : T →+* M)
    (x : ℕ → R) (t : Ext M R) : Prop :=
  ∃ p, Represents e i (series x).val p ∧ IsUnit (place v p) ∧
    place v p * t = place w p

theorem place_map (φ : R →ₐ[k] S) (v : T →+* M) (p : (R →+ k) →+ T) :
    expand M φ (place v p) = place v (transfer φ.toRingHom p) :=
  map_image (basis R) (basis S) φ.toRingHom p v _ _ (expand M φ) (fun _ => rfl)

theorem Ratio.map (h : Ratio e i v w x t) (φ : R →ₐ[k] S) :
    Ratio e i v w (φ ∘ x) (expand M φ t) := by
  obtain ⟨p,hp,hv,he⟩ := h
  refine ⟨transfer φ.toRingHom p,transfer_rep φ.toRingHom p hp,?_,?_⟩
  · rw [← place_map]
    exact hv.map (expand M φ)
  rw [← place_map,← place_map,← map_mul,he]

omit [Algebra k R] [Finite R] in
theorem unique_rep {p q : (R →+ k) →+ T} (hp : Represents e i (series x).val p)
    (hq : Represents e i (series x).val q) : p = q := by
  apply AddMonoidHom.ext
  intro f
  apply i.injective
  rw [hp,hq]

theorem Ratio.unique (h : Ratio e i v w x t) (h' : Ratio e i v w x u) : t = u := by
  obtain ⟨p,hp,hv,he⟩ := h
  obtain ⟨q,hq,_,he'⟩ := h'
  obtain rfl := unique_rep hp hq
  exact (IsUnit.isUnit_iff_mulLeft_bijective.mp hv).1 (he.trans he'.symm)

theorem Ratio.eq_one (h : Ratio e i v w x t) {p : (R →+ k) →+ T}
    (hp : Represents e i (series x).val p) :
    t = 1 ↔ place v p = place w p := by
  obtain ⟨q,hq,hv,he⟩ := h
  obtain rfl := unique_rep hp hq
  constructor
  · intro h; rwa [h,mul_one] at he
  intro h
  apply (IsUnit.isUnit_iff_mulLeft_bijective.mp hv).1
  change place v p * t = place v p * 1
  rw [he,mul_one,h]

variable [CharP T 2] [CharP (R ⊗[k] R) 2] [Finite (R ⊗[k] R)]
    {C : Cut} {L N : ℕ} {W : ℕ → AddSubgroup (R ⊗[k] R)}

theorem Ratio.tensor (h : Ratio e i v w x t)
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
  refine multiply (basis _) (coeR M _).toRingHom e i v sep
    (also (inL R).toRingHom hx) (also (inR R).toRingHom hx) g g' hn
    (fun j => congrArg (inL R) (hx' j)) (fun j => congrArg (inR R) (hx' j)) h₀ ha
    (hs _) (hs _) hr hw (hi _) (hi _) (hh _) (hh _) he ?_
  change place v (transfer (inR R).toRingHom p) * _ =
    _ * place v (transfer (inR R).toRingHom p)
  rw [← place_map]
  exact (commutes t (place v p)).symm.eq

end

end UnitDistance.BinaryTower.Presentation.Cycling
