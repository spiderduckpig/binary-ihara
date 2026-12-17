module

public import UnitDistance.BinaryTower.CyclingTerms

@[expose] public section

/-!
# Local algebra certificates at every finite precision

A single Galois group spans all truncations. The product of two
coefficient functions at precision m can be read at precision 2m. This
gives a diagonal on any sufficiently shallow quotient of the local image
without requiring such a diagonal on the full truncated algebra.
-/

namespace UnitDistance.Ihara.Wild
open UnitDistance.BinaryTower
open Presentation Presentation.Cycling
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000
noncomputable section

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
variable {R S E : Type} [Ring R] [Algebra k R] [Ring S] [Algebra k S]
    [Field E] [Algebra k E]

/-- The field embedding may be chosen after fixing the local field E. -/
def change (j : E →+* M) (R : Type) [Ring R] [Algebra k R] :
    Ext E R →ₐ[k] Ext M R :=
  Algebra.TensorProduct.map (show E →ₐ[k] M from
    { j with
      commutes' := by
        intro x
        change j (algebraMap k E x) = _
        rcases (by decide : ∀ z : k, z = 0 ∨ z = 1) x with rfl | rfl <;> simp })
    (AlgHom.id k R)

theorem change_smul (j : E →+* M) (a : E) (x : Ext E R) :
    change j R (a • x) = j a • change j R x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]
  | tmul b t =>
    rw [TensorProduct.smul_tmul',smul_eq_mul]
    change j (a*b) ⊗ₜ[k] t = j a • (j b ⊗ₜ[k] t)
    rw [map_mul,TensorProduct.smul_tmul',smul_eq_mul]

theorem change_expand (j : E →+* M) (φ : R →ₐ[k] S) (x : Ext E R) :
    expand M φ (change j R x) = change j S (expand E φ x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul a t => rfl

theorem change_span (j : E →+* M) (p : G →* Ext E R)
    (h : Submodule.span E (Set.range p) = ⊤) :
    Submodule.span M (Set.range ((change j R).toMonoidHom.comp p)) = ⊤ := by
  let S := Submodule.span M (Set.range ((change j R).toMonoidHom.comp p))
  have step (x : Ext E R) : change j R x ∈ S := by
    have hx : x ∈ Submodule.span E (Set.range p) := by rw [h]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g,rfl⟩ := hx
      exact Submodule.subset_span ⟨g,rfl⟩
    | zero => rw [map_zero]; exact S.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
    | smul a x _ hx => rw [change_smul]; exact S.smul_mem _ hx
  apply top_unique
  intro x hx
  clear hx
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => exact S.add_mem hx hy
  | tmul a t =>
    have hv := step ((1:E) ⊗ₜ[k] t)
    change j 1 ⊗ₜ[k] t ∈ S at hv
    rw [map_one] at hv
    rw [single]
    exact S.smul_mem _ hv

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
end
end UnitDistance.Ihara.Wild
