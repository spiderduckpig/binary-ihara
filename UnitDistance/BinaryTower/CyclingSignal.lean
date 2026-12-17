module

public import UnitDistance.BinaryTower.CyclingRatio

@[expose] public section

/-! Compare specializations using the ratio with a common clock. The product assertion uses the full tensor square. -/
namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open scoped TensorProduct Classical
open Slope Slope.Weights Slope.Fusion Module Finset
noncomputable section
variable {R S : Type} [Ring R] [Algebra k R] [Finite R] [Ring S] [Algebra k S] [Finite S]
    {K T M : Type} [Field K] [Field T] [Field M] [Algebra k M]
    {e : PowerSeries k →+* K} {i : T →+* K} {v w : T →+* M}
    {x : ℕ → R} {t u : Ext M R}

def Signal (e : PowerSeries k →+* K) (i : T →+* K) (v w : T →+* M)
    (x : ℕ → R) (b : R) (n : ℕ) (s : Ext M R) : Prop :=
  ∃ a, Ratio e i v w x a ∧ s = a * (coeR M R b)^n

variable {b : R} {n : ℕ}

theorem Signal.map (h : Signal e i v w x b n t) (φ : R →ₐ[k] S) :
    Signal e i v w (φ ∘ x) (φ b) n (expand M φ t) := by
  obtain ⟨a,h,rfl⟩ := h
  exact ⟨_,h.map φ,by rw [map_mul,map_pow,expand_single]⟩

theorem Signal.unique (h : Signal e i v w x b n t) (h' : Signal e i v w x b n u) : t = u := by
  obtain ⟨a,h,rfl⟩ := h
  obtain ⟨c,h',rfl⟩ := h'
  rw [h.unique h']

theorem Signal.restrict {y : ℕ → S} {c : S} {s : Ext M S}
    (h : Signal e i v w x b n t) (h' : Signal e i v w y c n s)
    (φ : R →ₐ[k] S) (hx : φ ∘ x = y) (hc : φ b = c) :
    expand M φ t = s := by
  apply Signal.unique _ h'
  rw [← hx,← hc]
  exact h.map φ

variable [CharP T 2] [CharP (R ⊗[k] R) 2] [Finite (R ⊗[k] R)]
    {C : Cut} {L N : ℕ} {W : ℕ → AddSubgroup (R ⊗[k] R)}

theorem Signal.diagonal (h : Signal e i v w x b n t)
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
  rw [he,hc,hp.tensor hx hx' g g' h₀ hn ha hw hz,map_mul]
  let l := expand M (inL R)
  let r := expand M (inR R)
  let q := coeR M R b
  change l p * r p * (l q * r q)^n = l (p*q^n) * r (p*q^n)
  have hn' : Commute (l q) (r q) := commutes q q
  have hp' : Commute (l (q^n)) (r p) := commutes _ _
  rw [hn'.mul_pow,← map_pow l q n,← map_pow r q n,map_mul l,map_mul r]
  rw [mul_assoc,← mul_assoc (r p),← hp'.eq,mul_assoc,mul_assoc]

omit [CharP (R ⊗[k] R) 2] [Finite (R ⊗[k] R)] [Finite R] in
theorem ntensor (h : ∃ f : R →ₗ[k] k, f 1 = 1) :
    Nontrivial (R ⊗[k] R) := by
  obtain ⟨f,hf⟩ := h
  refine ⟨1 ⊗ₜ[k] (1:R),0,fun he => ?_⟩
  have eq := congrArg (Double.pair f f) he
  rw [Double.value,hf,mul_one,map_zero] at eq
  exact one_ne_zero eq

end

end UnitDistance.BinaryTower.Presentation.Cycling
