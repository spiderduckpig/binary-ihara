module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Algebra.Basic

@[expose] public section

/-! Finite interpolation from linear observations of a sequence of
realizations. Each additional point to exclude uses one pointwise
product, doubling the required depth. No finiteness of H is needed. -/
namespace UnitDistance.BinaryTower.CoinFive.Interpolate
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

variable (M : Type) [Field M] {H U : Type} [Group H] [Group U]
    {R : ℕ → Type} [∀ i, Ring (R i)] [∀ i, Algebra M (R i)]
    (π : ∀ i, H →* R i)

def Readable (i : ℕ) (f : H → M) : Prop :=
  ∃ l : R i →ₗ[M] M, ∀ h, l (π i h) = f h

structure Closure (m L : ℕ) : Prop where
  up : ∀ {i j : ℕ} {f : H → M}, i ≤ j → j ≤ L → Readable M π i f → Readable M π j f
  one : Readable M π m 1
  mul : ∀ {i : ℕ} {f g : H → M}, 2*i ≤ L →
    Readable M π i f → Readable M π i g → Readable M π (2*i) (f*g)

variable {M π} {m m' L : ℕ}

theorem Readable.smul {f : H → M} (hf : Readable M π m f) (a : M) :
    Readable M π m (a • f) := by
  obtain ⟨l,hl⟩ := hf
  exact ⟨a • l,fun h => by simp [hl]⟩

theorem Readable.sum {J : Type} (S : Finset J) (f : J → H → M)
    (h : ∀ j, Readable M π m (f j)) : Readable M π m (∑ j ∈ S, f j) := by
  choose l hl using h
  exact ⟨∑ j ∈ S, l j,fun x => by simp [LinearMap.sum_apply,Finset.sum_apply,hl]⟩

variable {q : H →* U}

/-- At depth m, one observation distinguishes any two unequal fibres. -/
theorem Closure.separate (c : Closure M π m L) (hq : Function.Surjective q)
    (he : ∀ x y, π m x = π m y ↔ q x = q y) (u v : U) :
    ∃ f : H → M, Readable M π m f ∧ (∀ x, q x = u → f x = 1) ∧
      (∀ x, q x = v → u ≠ v → f x = 0) := by
  by_cases huv : u = v
  · exact ⟨1,c.one,fun _ _ => rfl,fun _ _ h => (h huv).elim⟩
  obtain ⟨x,rfl⟩ := hq u
  obtain ⟨y,rfl⟩ := hq v
  have hn : π m x - π m y ≠ 0 := sub_ne_zero.mpr (fun h => huv ((he x y).mp h))
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one M hn
  obtain ⟨a,ha⟩ := c.one
  refine ⟨fun h => l (π m h) - l (π m y),⟨l - l (π m y) • a,fun h => ?_⟩,?_,?_⟩
  · simp [ha]
  · intro h hh
    dsimp only
    rw [(he h x).mpr hh,← map_sub,hl]
  · intro h hh _
    dsimp only
    rw [(he h y).mpr hh,sub_self]

theorem Closure.exclude (c : Closure M π m L) (hq : Function.Surjective q)
    (he : ∀ x y, π m x = π m y ↔ q x = q y) (u : U)
    (S : Finset U) (hs : m*2^S.card ≤ L) :
    ∃ f : H → M, Readable M π (m*2^S.card) f ∧ (∀ x, q x = u → f x = 1) ∧
      (∀ x, q x ∈ S → u ≠ q x → f x = 0) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by simpa using c.one,fun _ _ => rfl,fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert v S hv ih =>
    have hpow : m*2^(insert v S).card = 2*(m*2^S.card) := by
      rw [Finset.card_insert_of_notMem hv,pow_succ,← mul_assoc,mul_comm _ 2]
    rw [hpow] at hs ⊢
    have hle : m*2^S.card ≤ L := by omega
    obtain ⟨f,hf,hf₁,hf₀⟩ := ih hle
    obtain ⟨g,hg,hg₁,hg₀⟩ := c.separate hq he u v
    refine ⟨f*g,c.mul hs hf (c.up (Nat.le_mul_of_pos_right _ (by positivity)) hle hg),?_,?_⟩
    · intro x hx
      rw [Pi.mul_apply,hf₁ _ hx,hg₁ _ hx,one_mul]
    intro x hx hn
    rw [Pi.mul_apply]
    rcases Finset.mem_insert.mp hx with hx|hx
    · rw [hg₀ _ hx (by rwa [← hx]),mul_zero]
    rw [hf₀ _ hx hn,zero_mul]

theorem Closure.pullback [Finite U] (c : Closure M π m L) (hq : Function.Surjective q)
    (he : ∀ x y, π m x = π m y ↔ q x = q y)
    (hm : m*2^(Nat.card U) ≤ m') (hl : m' ≤ L) (f : U → M) :
    Readable M π m' (f ∘ q) := by
  let _ := Fintype.ofFinite U
  have ht : m*2^(Finset.univ : Finset U).card ≤ m' := by
    simpa [Nat.card_eq_fintype_card] using hm
  choose a ha ha₁ ha₀ using fun u => c.exclude hq he u Finset.univ (ht.trans hl)
  have hf : f ∘ q = ∑ u, f u • a u := by
    funext x
    rw [Finset.sum_apply,Finset.sum_eq_single (q x)]
    · simp [ha₁ (q x) x rfl]
    · intro u _ hn
      simp [ha₀ u x (Finset.mem_univ _) hn]
    simp
  rw [hf]
  exact c.up ht hl (Readable.sum _ _ (fun u => (ha u).smul _))

end
end UnitDistance.BinaryTower.CoinFive.Interpolate
