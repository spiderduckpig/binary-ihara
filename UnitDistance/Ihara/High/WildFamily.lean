module

public import UnitDistance.Ihara.High.CycleRead
public import UnitDistance.Ihara.High.CycleRatio

@[expose] public section

/-!
# Reading all local equations and the truncated diagonal

A coherent family follows from the single fundamental solution of
the largest precision. We keep the action of every Galois element.
-/

namespace UnitDistance.Ihara.High.Wild
open UnitDistance.BinaryTower.Presentation hiding longer
open UnitDistance.BinaryTower.Presentation.Cycling
  (expand inL inR period orb_weight ntensor paired inL_mem inR_mem entire cut)
open UnitDistance.Ihara.High.Cycling
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
noncomputable section

variable {d L r m : ℕ} {C : Cut}
    {M G K T : Type} [Group G] [Field M] [Algebra k M] [Field K] [Field T]
    {e : PowerSeries k →+* K} {i : T →+* K} {v : T →+* M} {w : G → T →+* M}
    {π : ∀ j, G →* Space M d C j r} {z : G → ℕ}

private theorem full_diagonal [CharP T 2] (h : Compatible L e i v w z π)
    (hr : L < 2^r) {a : T} (ha : i a = e PowerSeries.X) (hw : ∀ g, v a = w g a)
    (hm : 0 < m) (hl : 2*m ≤ L) :
    ∃ δ : Fiber d C (2*m) r →ₐ[k] Fiber d C m r ⊗[k] Fiber d C m r,
      ∀ g, expand M δ (π (2*m) g) =
        expand M (inL _) (π m g) * expand M (inR _) (π m g) := by
  let A := D d C m (2^r)
  obtain ⟨δ,hx,hu⟩ := diagonal d C hm (by omega : m < 2^r)
  refine ⟨δ,fun σ => ?_⟩
  let x := letters d C m (2^r)
  have ht : level x (m+1) = ⊥ := terminal _ _ _ _
  have hn : (level x (m+1)).toAddSubgroup = ⊥ := by rw [ht]; rfl
  have gx := orb_weight x (2^r)
  obtain ⟨ε,_⟩ := High.Cycling.scalar d C r hm
  let : CharP A 2 := High.Cycling.char d C _ hm
  let : Nontrivial (A ⊗[k] A) := ntensor ⟨ε.toLinearMap,map_one ε⟩
  let : CharP (A ⊗[k] A) 2 :=
    charP_of_injective_algebraMap (algebraMap k (A ⊗[k] A)).injective 2
  let : Finite (A ⊗[k] A) := Module.finite_of_finite k
  exact signal_diagonal (h m hm (by omega) σ)
    (longer gx hn (equations _ _ _ _) (by omega : m ≤ 2*m))
    (period (unit_pow d C hm (by omega : m < 2^r)))
    (paired gx (inL A) (fun _ h => inL_mem h))
    (paired gx (inR A) (fun _ h => inR_mem h))
    (entire (whole _)) (cut ht) ha (hw σ) (h _ (by omega) hl σ) δ hx hu

theorem coherent [CharP T 2] (h : Compatible L e i v w z π)
    (hr : L < 2^r) {a : T} (ha : i a = e PowerSeries.X) (hw : ∀ g, v a = w g a)
    (hzero : ∀ g, π 0 g = 1)
    (hspan : ∀ m, 0 < m → m ≤ L → Submodule.span M (Set.range (π m)) = ⊤) :
    Coherent d C L r π := by
  refine ⟨hzero,hspan,?_,fun _ hm hl => full_diagonal h hr ha hw hm hl⟩
  intro m n hm hmn hl
  obtain ⟨φ,hx,ht,hφ,_⟩ := reduction d C hm hmn (by omega : m < 2^r)
  exact ⟨φ,hφ,fun σ => (h n (by omega) hl σ).restrict (h m hm (by omega) σ) φ hx ht⟩

theorem Coherent.reindex {H : Type} [Group H] (h : Coherent d C L r π) (p : H →* G)
    (hp : Function.Surjective p) :
    Coherent d C L r (fun m => (π m).comp p) := by
  constructor
  · exact fun g => h.zero (p g)
  · intro m hm hl
    have he : Set.range ((π m).comp p) = Set.range (π m) := by
      ext z
      constructor
      · rintro ⟨g,rfl⟩; exact ⟨p g,rfl⟩
      rintro ⟨g,rfl⟩
      obtain ⟨u,rfl⟩ := hp g
      exact ⟨u,rfl⟩
    rw [he,h.span m hm hl]
  · intro m n hm hmn hl
    obtain ⟨φ,hφ,hp⟩ := h.lower m n hm hmn hl
    exact ⟨φ,hφ,fun g => hp (p g)⟩
  · intro m hm hl
    obtain ⟨δ,hδ⟩ := h.diagonal m hm hl
    exact ⟨δ,fun g => hδ (p g)⟩

end
end UnitDistance.Ihara.High.Wild
