module

public import UnitDistance.BinaryTower.BaseDepth
public import UnitDistance.BinaryTower.LocalGalois

@[expose] public section

/-! A single additive constant suffices for all Taylor orders of the
coordinates of a given conjugate and shift. -/
namespace UnitDistance.BinaryTower.Slope.Hasse
open PowerSeries Finset Coordinates Coordinates.Place Depth
set_option autoImplicit false
set_option maxHeartbeats 420000
noncomputable section

variable {B E : Type} [Field B] [Field E] [Algebra (Laurent B) E]
    [CharP B 2] [CharP E 2] {A : Cut} {D : Depth E} {e : ℤ} (d : BaseDepth B D (e*A.b))
    (T : Expansion B E) {R : Type} [Ring R] [CharP R 2] [Finite R]
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {L N : ℕ}

theorem scale_width (he : 0 ≤ e) {a b : ℕ} (hb : b ∈ range (width A L a + 1)) (m : ℤ) :
    m - e*slack A (L+1) L L - e*A.a*a ≤ (b:ℤ)*(-(e*A.b))+m := by
  have he' : (A.b:ℤ)*b ≤ A.a*(a:ℤ) + ↑(slack A (L+1) L L) := by exact_mod_cast width_le hb
  nlinarith [mul_le_mul_of_nonneg_left he' he]

include d in
theorem coordinate_depth (he : 0 ≤ e) (hN : 0 < N) (hx : ∀ i, x (i+N) = x i)
    (h₀ : W 0 = ⊤) (hn : W (L+1) = ⊥) (g : Weights W x) (h : Anchors A x L)
    (w : ground B x N →+* E) (ht : algebraMap (Laurent B) E (s B) * w (pole B x N) = 1)
    (j : ℕ) (f : R →+ k) : D.Bounded (e*A.a) (T.op (point (coeffs B) hN hx w j f)) := by
  classical
  have hp : D.At (-(e*A.b)) (w (pole B x N)) := by
    rw [← inv_eq_of_mul_eq_one_right ht]
    exact d.time.inv
  let ψ := point (coeffs B) hN hx w j
  letI : Finite (R →+ k) := Finite.of_injective (fun l : R →+ k => (l : R → k))
    (fun a b h => DFunLike.ext' h)
  letI := Fintype.ofFinite (R →+ k)
  obtain ⟨l,_,hl⟩ := exists_min_image univ (fun l => D.v (ψ l)) univ_nonempty
  have hl' (q : R →+ k) : D.Over (D.v (ψ l)) (ψ q) :=
    (D.cover _).weaken (hl q (mem_univ _))
  refine ⟨D.v (ψ l) - e*slack A (L+1) L L,?_⟩
  intro a
  rw [coefficient (coeffs B) hN hx (Coordinates.parameter B) w T h₀ hn g h ht]
  apply over_sum
  intro b hb
  exact ((hp.over.pow b).mul (hl' _)).weaken (scale_width he hb _)

theorem adjoin_images {F K M : Type} [Field F] [Field K] [Field M] [Algebra F K] [Algebra M E]
    {s : Set K} (w : IntermediateField.adjoin F s →+* E) (S : IntermediateField M E)
    (hs : ∀ y, ∀ hy : y ∈ s, w ⟨y,IntermediateField.subset_adjoin F s hy⟩ ∈ S)
    (hf : ∀ z, w (algebraMap F _ z) ∈ S) : ∀ z, w z ∈ S := by
  rintro ⟨z,hz⟩
  refine IntermediateField.adjoin_induction (F:=F) (E:=K) (s:=s) (p:=fun a ha => w ⟨a,ha⟩ ∈ S)
    hs hf ?_ ?_ ?_ hz
  · intro a b ha hb h₁ h₂
    change w ((⟨a,ha⟩ : IntermediateField.adjoin F s) + (⟨b,hb⟩ : IntermediateField.adjoin F s)) ∈ S
    rw [map_add]; exact S.add_mem h₁ h₂
  · intro a ha h₁
    change w (⟨a,ha⟩ : IntermediateField.adjoin F s)⁻¹ ∈ S
    rw [map_inv₀]; exact S.inv_mem h₁
  · intro a b ha hb h₁ h₂
    change w ((⟨a,ha⟩ : IntermediateField.adjoin F s) * (⟨b,hb⟩ : IntermediateField.adjoin F s)) ∈ S
    rw [map_mul]; exact S.mul_mem h₁ h₂

end
end UnitDistance.BinaryTower.Slope.Hasse
