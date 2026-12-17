module

public import UnitDistance.Ihara.High.CycleCore
public import UnitDistance.Ihara.Wild.Coherent
public import UnitDistance.BinaryTower.CoinFiveFactor

@[expose] public section

/-! Scalar extension, compatibility and augmentation for the new presentations. -/
namespace UnitDistance.Ihara.High
open UnitDistance.BinaryTower.Presentation
open UnitDistance.BinaryTower.Presentation.Cycling
  (mapped orbit clock coeR Signal test_group expand inL inR pairForm paired_value)
open UnitDistance.BinaryTower.CoinFive.Interpolate
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000
noncomputable section

namespace Cycling
variable {m n r : ℕ}

theorem reduction (d : ℕ) (C : Cut) (hm : 0 < m) (hle : m ≤ n) (hr : m < 2^r) :
    ∃ φ : D d C n (2^r) →ₐ[k] D d C m (2^r),
      φ ∘ alphabet d C n r = alphabet d C m r ∧ φ (tick d C n r) = tick d C m r ∧
      (∀ j, φ (letters d C n (2^r) j) = letters d C m (2^r) j) ∧
      Function.Surjective φ := by
  obtain ⟨φ,hφ,_,hs⟩ := reduce d C hm hle hr hr
  refine ⟨φ,?_,?_,hφ,hs⟩
  · have he : φ.toRingHom ∘ letters d C n (2^r) = letters d C m (2^r) := funext hφ
    exact (mapped φ.toRingHom _).trans (by rw [he])
  · rw [tick,clock,map_add,map_one,hφ]; rfl

theorem scalar (d : ℕ) (C : Cut) (r : ℕ) (hm : 0 < m) :
    ∃ φ : D d C m (2^r) →ₐ[k] k, ∀ j, φ (letters d C m (2^r) j) = 0 := by
  apply lift _ (fun _ => 0)
  intro a ha
  have hh : a ∈ level X 1 := down X (by decide : 1 ≤ 2) (all_quad d C _ hm ha)
  clear ha
  induction hh using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨u,hu,rfl⟩ := ha
    rw [eval_word]
    cases u with
    | nil => simp at hu
    | cons i l => rw [cons,zero_mul]
  | zero => rw [map_zero]
  | add _ _ _ _ h h' => rw [map_add,h,h',zero_add]
  | smul c _ _ h => rw [map_smul,h,smul_zero]

theorem one_test (M : Type) [Field M] [Algebra k M] (d : ℕ) (C : Cut) (r : ℕ)
    (hm : 0 < m) :
    ∃ ℓ : Space M d C m r →ₐ[M] M,
      ∀ j, ℓ (coeR M _ (letters d C m (2^r) j)) = 0 := by
  obtain ⟨φ,hφ⟩ := scalar d C r hm
  let ψ := (Algebra.ofId k M).comp φ
  let ℓ := Algebra.TensorProduct.lift (AlgHom.id M M) ψ (fun _ _ => Commute.all _ _)
  refine ⟨ℓ,fun j => ?_⟩
  change ℓ ((1:M) ⊗ₜ[k] letters d C m (2^r) j) = 0
  simp [ℓ,ψ,Algebra.TensorProduct.lift_tmul,hφ]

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

end Cycling

namespace Wild
open UnitDistance.Ihara.High.Cycling
open UnitDistance.Ihara.Wild (change change_expand change_span)

abbrev Fiber (d : ℕ) (C : Cut) (m r : ℕ) := D d C m (2^r)

variable {d L r m n : ℕ} {C : Cut}
    {G M : Type} [Group G] [Field M] [Algebra k M]

structure Coherent (d : ℕ) (C : Cut) (L r : ℕ)
    (π : ∀ m, G →* Space M d C m r) : Prop where
  zero : ∀ g, π 0 g = 1
  span : ∀ m, 0 < m → m ≤ L → Submodule.span M (Set.range (π m)) = ⊤
  lower : ∀ m n, 0 < m → m ≤ n → n ≤ L →
    ∃ φ : Fiber d C n r →ₐ[k] Fiber d C m r,
      (∀ i, φ (letters d C n (2^r) i) = letters d C m (2^r) i) ∧
      ∀ g, expand M φ (π n g) = π m g
  diagonal : ∀ m, 0 < m → 2*m ≤ L →
    ∃ δ : Fiber d C (2*m) r →ₐ[k] Fiber d C m r ⊗[k] Fiber d C m r,
      ∀ g, expand M δ (π (2*m) g) =
        expand M (inL _) (π m g) * expand M (inR _) (π m g)

variable {π : ∀ j, G →* Space M d C j r}

theorem augmentation [CharP M 2] (hp : IsPGroup 2 G) (p : G →* Space M d C m r)
    (hm : 0 < m) :
    ∃ ε : Space M d C m r →ₐ[M] M,
      (∀ i, ε (singleLetter M d C m r i) = 0) ∧ ∀ g, ε (p g) = 1 := by
  obtain ⟨ε,hε⟩ := one_test M d C r hm
  exact ⟨ε,hε,test_group ε p hp⟩

theorem Coherent.product (h : Coherent d C L r π) (hm : 0 < m) (hl : 2*m ≤ L)
    (a b : Space M d C m r →ₗ[M] M) :
    ∃ c : Space M d C (2*m) r →ₗ[M] M, ∀ g,
      c (π (2*m) g) = a (π m g) * b (π m g) := by
  obtain ⟨δ,hδ⟩ := h.diagonal m hm hl
  exact ⟨(pairForm a b).comp (expand M δ).toLinearMap, fun g => by
    change pairForm a b (expand M δ (π (2*m) g)) = _
    rw [hδ,paired_value]⟩

theorem Coherent.up (h : Coherent d C L r π) (hm : 0 < m) (hmn : m ≤ n)
    (hl : n ≤ L) (a : Space M d C m r →ₗ[M] M) :
    ∃ c : Space M d C n r →ₗ[M] M, ∀ g, c (π n g) = a (π m g) := by
  obtain ⟨φ,_,hφ⟩ := h.lower m n hm hmn hl
  exact ⟨a.comp (expand M φ).toLinearMap, fun g => congrArg a (hφ g)⟩

section
variable {E : Type} [Field E] [Algebra k E]

theorem Coherent.extend {q : ∀ j, G →* Space E d C j r} (h : Coherent d C L r q)
    (j : E →+* M) :
    Coherent d C L r (fun m => (change j _).toMonoidHom.comp (q m)) := by
  constructor
  · intro g
    change change j _ (q 0 g) = 1
    rw [h.zero,map_one]
  · intro m hm hl
    exact change_span j _ (h.span m hm hl)
  · intro m n hm hmn hl
    obtain ⟨φ,hφ,hp⟩ := h.lower m n hm hmn hl
    exact ⟨φ,hφ,fun g => (change_expand j φ _).trans (congrArg (change j _) (hp g))⟩
  · intro m hm hl
    obtain ⟨δ,hδ⟩ := h.diagonal m hm hl
    refine ⟨δ,fun g => ?_⟩
    change expand M δ (change j _ (q (2*m) g)) =
      expand M (inL _) (change j _ (q m g)) * expand M (inR _) (change j _ (q m g))
    rw [change_expand,hδ,map_mul,change_expand,change_expand]

end

theorem lift_relations {R : Type} [Ring R] [Algebra M R] [Algebra k R]
    (u : Space M d C L r →ₐ[M] R) (p : Free (Fin (d+2)))
    (hp : p ∈ constraints d C L (2^r)) :
    eval (fun i => u (singleLetter M d C L r i)) p = 0 := by
  let φ : D d C L (2^r) →+* R := u.toRingHom.comp (coeR M _).toRingHom
  have he (z : Free (Fin (d+2))) :
      eval (fun i => u (singleLetter M d C L r i)) z =
        φ (project (constraints d C L (2^r)) z) := by
    have hz : z ∈ level X 0 := by rw [all_words]; trivial
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨l,_,rfl⟩ := hz
      rw [eval_word,map_word,word,word,map_list_prod,List.map_map]
      rfl
    | zero => simp
    | add a b _ _ ha hb => rw [map_add,map_add,map_add,ha,hb]
    | smul c a _ ha =>
      rcases (by decide : ∀ z : k, z = 0 ∨ z = 1) c with rfl | rfl <;> simp [ha]
  rw [he,vanishes _ hp,map_zero]


section
open UnitDistance.GroupAugmentation
variable {N : ℕ} {P : Type} [Group P] [CharP M 2]

theorem Coherent.closed (h : Coherent d C L r π) (hp : IsPGroup 2 G) (hn : 0 < N) :
    Closure M π N L where
  one := observe_one hp hn
  up := by
    rintro i j f hij hj ⟨p,hp'⟩
    by_cases hi : i = 0
    · subst i
      by_cases hj' : j = 0
      · subst j; exact ⟨p,hp'⟩
      have he : f = p 1 • (1 : G → M) := by
        funext g
        rw [← hp',h.zero,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
      rw [he]
      exact (observe_one hp (by omega : 0 < j)).smul _
    obtain ⟨c,hc⟩ := h.up (by omega : 0 < i) hij hj p
    exact ⟨c,fun g => (hc g).trans (hp' g)⟩
  mul := by
    rintro i f g hi ⟨p,hp'⟩ hg
    by_cases hi' : i = 0
    · subst i
      have he : f*g = p 1 • g := by
        funext s
        rw [Pi.mul_apply,← hp',h.zero]
        rfl
      rw [he,mul_zero]
      exact hg.smul _
    obtain ⟨q,hq⟩ := hg
    obtain ⟨c,hc⟩ := h.product (by omega : 0 < i) hi p q
    exact ⟨c,fun s => by rw [hc,hp',hq,Pi.mul_apply]⟩

omit [CharP M 2] in
theorem Coherent.ext {R : Type} [Ring R] [Algebra M R] (h : Coherent d C L r π)
    (hl : 0 < L) (u v : Space M d C L r →ₐ[M] R) (he : ∀ g, u (π L g) = v (π L g))
    (x : Space M d C L r) : u x = v x := by
  have hx : x ∈ Submodule.span M (Set.range (π L)) := by rw [h.span L hl le_rfl]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    exact he _
  | zero => rw [map_zero,map_zero]
  | add a b _ _ ha hb => rw [map_add,map_add,ha,hb]
  | smul t a _ ha => rw [map_smul,map_smul,ha]

theorem Coherent.lift_aug (h : Coherent d C L r π) (hp : IsPGroup 2 G)
    (hl : 0 < L) {q : G →* P} {u : Space M d C L r →ₐ[M] A M P}
    (hu : ∀ g, u (π L g) = delta M (q g)) (i : Fin (d+2)) :
    u (singleLetter M d C L r i) ∈ power M P 1 := by
  rw [power_one,LinearMap.mem_ker]
  obtain ⟨ε,hε,ha⟩ := High.Wild.augmentation hp (π L) hl
  have he (g : G) : (GroupAugmentation.augmentation M P).comp u (π L g) = ε (π L g) := by
    rw [AlgHom.comp_apply,hu,augmentation_delta,ha]
  exact (h.ext hl _ _ he _).trans (hε i)

end
end Wild
end
end UnitDistance.Ihara.High
