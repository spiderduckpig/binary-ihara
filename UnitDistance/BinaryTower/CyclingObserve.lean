module

public import UnitDistance.BinaryTower.CyclingCompare
public import UnitDistance.BinaryTower.CoinFiveInterpolate

@[expose] public section

/-! The finite realizations satisfy the observation hypotheses of interpolation. -/
namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open scoped TensorProduct Classical
open Slope Slope.Weights Slope.Fusion Module Finset
noncomputable section
open CoinFive.Interpolate

variable {M K T G : Type} [Field M] [Algebra k M] [Field K] [Field T] [Group G]
    {d L m n r : ℕ} {C : Cut}
    {e : PowerSeries k →+* K} {i : T →+* K} {v : T →+* M} {w : G → T →+* M}
    {π : ∀ j, G →* Space M d C j r} {z : G → ℕ}

def Compatible (L : ℕ) (e : PowerSeries k →+* K) (i : T →+* K) (v : T →+* M)
    (w : G → T →+* M) (z : G → ℕ) (π : ∀ j, G →* Space M d C j r) : Prop :=
  ∀ j, 0 < j → j ≤ L → ∀ g,
    Signal e i v (w g) (alphabet d C j r) (tick d C j r) (z g) (π j g)

theorem observe_one [CharP M 2] (hh : IsPGroup 2 G) (hm : 0 < m) :
    Readable M π m 1 := by
  obtain ⟨ℓ,_⟩ := one_test M d C r hm
  exact ⟨ℓ.toLinearMap,fun g => test_group ℓ (π m) hh g⟩

theorem Compatible.above (h : Compatible L e i v w z π) (hr : L < 2^r)
    (hm : 0 < m) (hmn : m ≤ n) (hn : n ≤ L) :
    ∃ ψ : Space M d C n r →ₐ[M] Space M d C m r, ∀ g, ψ (π n g) = π m g := by
  obtain ⟨φ,hx,hu,_,_⟩ := reduction d C hm hmn (by omega : m < 2^r)
  exact ⟨expand M φ,fun g => (h n (by omega) hn g).restrict (h m hm (by omega) g) φ hx hu⟩

theorem Compatible.product [CharP T 2] (h : Compatible L e i v w z π) (hr : L < 2^r)
    {a : T} (ha : i a = e PowerSeries.X) (hw : ∀ g, v a = w g a)
    (hm : 0 < m) (hl : 2*m ≤ L) {f g : G → M}
    (hf : Readable M π m f) (hg : Readable M π m g) :
    Readable M π (2*m) (f*g) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  let A := D d C m (2^r)
  obtain ⟨δ,hx,hu⟩ := diagonal d C hm (by omega : m < 2^r)
  refine ⟨(pairForm p q).comp (expand M δ).toLinearMap,fun σ => ?_⟩
  let x := letters d C m (2^r)
  have ht : level x (m+1) = ⊥ := terminal _ _ _ _
  have hn : (level x (m+1)).toAddSubgroup = ⊥ := by rw [ht]; rfl
  have gx := orb_weight x (2^r)
  obtain ⟨ε,_⟩ := scalar d C r hm
  let : CharP A 2 := char d C _ hm
  let : Nontrivial (A ⊗[k] A) := ntensor ⟨ε.toLinearMap,map_one ε⟩
  let : CharP (A ⊗[k] A) 2 :=
    charP_of_injective_algebraMap (algebraMap k (A ⊗[k] A)).injective 2
  let : Finite (A ⊗[k] A) := Module.finite_of_finite k
  have he := (h m hm (by omega) σ).diagonal
    (longer gx hn (equations _ _ _ _) (by omega : m ≤ 2*m))
    (period (unit_pow d C hm (by omega : m < 2^r)))
    (paired gx (inL A) (fun _ h => inL_mem h))
    (paired gx (inR A) (fun _ h => inR_mem h))
    (entire (whole _)) (cut ht) ha (hw σ) (h _ (by omega) hl σ) δ hx hu
  change pairForm p q (expand M δ (π (2*m) σ)) = f σ * g σ
  rw [he,paired_value,hp,hq]

theorem Compatible.closure [CharP T 2] [CharP M 2]
    (h : Compatible L e i v w z π) (hr : L < 2^r)
    {a : T} (ha : i a = e PowerSeries.X) (hw : ∀ g, v a = w g a)
    (hh : IsPGroup 2 G) (h₀ : ∀ g, π 0 g = 1) (hm : 0 < m) :
    Closure M π m L where
  one := observe_one hh hm
  up := by
    rintro j l f hjl hl ⟨p,hp⟩
    by_cases hj : j = 0
    · subst j
      by_cases hll : l = 0
      · subst l; exact ⟨p,hp⟩
      have e : f = p 1 • (1 : G → M) := by
        funext g
        rw [← hp,h₀,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
      rw [e]
      exact (observe_one hh (by omega : 0 < l)).smul _
    obtain ⟨ψ,hψ⟩ := h.above hr (by omega) hjl hl
    exact ⟨p.comp ψ.toLinearMap,fun g => (congrArg p (hψ g)).trans (hp g)⟩
  mul := by
    intro j f g hj hf hg
    by_cases hj' : j = 0
    · subst j
      obtain ⟨p,hp⟩ := hf
      have e : f*g = p 1 • g := by
        funext s
        rw [Pi.mul_apply,← hp,h₀]
        rfl
      rw [e,mul_zero]
      exact hg.smul _
    exact h.product hr ha hw (by omega) hj hf hg

end

end UnitDistance.BinaryTower.Presentation.Cycling
