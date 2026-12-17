module

public import UnitDistance.BinaryTower.CyclingGalois

@[expose] public section

/-! Specialize once to every depth. All of the resulting kernels are invariant under the ambient group. -/
namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open scoped TensorProduct Classical
open Slope Slope.Weights Slope.Fusion Module Finset
noncomputable section
open Slope.Coordinates Ramification.Compare.Transport
variable {R S : Type} [Ring R] [Ring S] [Algebra k R] [Algebra k S]
    {M F K B : Type} [Field M] [Field F] [Field K] [Field B] [Algebra F K] [Algebra B M]
    [Algebra k M] {d L l r : ℕ} {C : Cut}

theorem tensor_map (φ : R →ₐ[k] S) (γ : Gal(M/B)) (y : Ext M R) :
    expand M φ (Tensor.α R γ y) = Tensor.α S γ (expand M φ y) := by
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => rw [map_add,map_add,hy,hz,map_add,map_add]
  | tmul => rfl

theorem specialize_all {T : Type} [Field T] {e : PowerSeries k →+* K} {i : T →+* K}
    {v : T →+* M} (H : Subgroup Gal(M/B)) [H.Normal] {w : H → T →+* M} {n : H → ℕ}
    (hr : L < 2^r) (p : H →* Space M d C L r)
    (hs : ∀ σ, Signal e i v (w σ) (alphabet d C L r) (tick d C L r) (n σ) (p σ))
    (hb : ∀ (γ : Gal(M/B)), ∃ a, IsUnit a ∧ ∀ σ : H,
      p (MulAut.conjNormal γ σ) * a = a * Tensor.α _ γ (p σ)) :
    ∃ π : ∀ j, H →* Space M d C j r,
      Compatible L e i v w n π ∧ (∀ g, π 0 g = 1) ∧
      ∀ j (γ : Gal(M/B)) (σ : H), π j σ = 1 → π j (MulAut.conjNormal γ σ) = 1 := by
  have step (j : ℕ) : ∃ p' : H →* Space M d C j r,
      (0 < j → j ≤ L → ∀ σ,
        Signal e i v (w σ) (alphabet d C j r) (tick d C j r) (n σ) (p' σ)) ∧
      (j = 0 → ∀ g, p' g = 1) ∧
      ∀ (γ : Gal(M/B)) (σ : H), p' σ = 1 → p' (MulAut.conjNormal γ σ) = 1 := by
    by_cases hj : 0 < j ∧ j ≤ L
    · obtain ⟨φ,hx,hu,_,_⟩ := reduction d C hj.1 hj.2 (by omega : j < 2^r)
      let q := expand M φ
      refine ⟨q.toMonoidHom.comp p,fun _ _ σ => ?_,fun h => by omega,?_⟩
      · have h := (hs σ).map φ
        rw [hx,hu] at h
        exact h
      intro γ σ h
      obtain ⟨a,ha,hb⟩ := hb γ
      change q (p σ) = 1 at h
      change q (p (MulAut.conjNormal γ σ)) = 1
      apply (ha.map q).mul_right_cancel
      rw [← map_mul,hb,map_mul,tensor_map φ,show expand M φ (p σ) = 1 from h,
        map_one,mul_one,one_mul]
    exact ⟨1,fun hj' hl => (hj ⟨hj',hl⟩).elim,fun _ _ => rfl,fun _ _ _ => rfl⟩
  choose π h using step
  exact ⟨π,fun j => (h j).1,(h 0).2.1 rfl,fun j => (h j).2.2⟩

theorem systems [CharP M 2] (H : Subgroup Gal(M/B)) [H.Normal]
    (e : PowerSeries k →+* K) (hl : 0 < L) (hr : L < 2^r)
    (v : field F e (alphabet d C L r) ((d+1)*2^r) →+* M)
    (hX : e PowerSeries.X ∈ (⊥ : IntermediateField F K))
    (hs : ∀ σ : Gal(M/B), σ (v (param F e _ _ hX)) = v (param F e _ _ hX))
    (n : H → ℕ) (ho : n 1 = 0) (hm : ∀ σ γ, n (σ*γ) ≡ n σ + n γ [MOD 2^r])
    (hn : ∀ σ γ, n (MulAut.conjNormal σ γ) = n γ)
    (ha : ∀ (σ : H) (z : M), z^(2^((d+1)*2^r)) = z → σ.val z = z^(2^((d+1)*n σ))) :
    ∃ π : ∀ j, H →* Space M d C j r,
      Compatible L e (field F e _ _).val.toRingHom v
        (fun σ : H => conjugated e v σ.val) n π ∧ (∀ g, π 0 g = 1) ∧
      ∀ j (γ : Gal(M/B)) (σ : H), π j σ = 1 → π j (MulAut.conjNormal γ σ) = 1 := by
  let x := letters d C L (2^r)
  let : CharP (D d C L (2^r)) 2 := char d C _ hl
  have hp : 0 < 2^r := by positivity
  have hu := unit_pow d C hl hr
  have ht : ∀ a, clock x * rotate hp hu a = a * clock x := by
    intro a
    change clock x * (clock x ^ (2^r-1)*a*clock x) = _
    rw [← mul_assoc,← mul_assoc,(undo hp hu).1,one_mul]
  have he : (level x 0).toAddSubgroup = ⊤ := by rw [whole]; rfl
  have hc : (level x (L+1)).toAddSubgroup = ⊥ := by rw [show level x (L+1) = ⊥ from terminal _ _ _ _]; rfl
  obtain ⟨p,hs',hb⟩ := galois H e (by positivity : 0 < (d+1)*2^r)
    (period hu) v (orb_weight x _) he hc hX hs (rotate hp hu) (turn hp hu)
    (clock x) ht hu n ho hm hn ha
  exact specialize_all H hr p hs' hb

end

end UnitDistance.BinaryTower.Presentation.Cycling
