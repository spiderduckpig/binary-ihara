module

public import UnitDistance.Ihara.Separating
public import UnitDistance.Ihara.EulerTransfer

@[expose] public section

/-!
# From a principal-part index to a normalized curve

A single rational place rigidifies the constants. In particular the
genus can be read off from the index without calculating the kernel
in a basis of the affine algebra.
-/
namespace UnitDistance.Ihara.Curve.Place
open Seed Line Triangular Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {K I : Type} [Field K] [Algebra k K] [Finite I] {t : K} {P : I → Place K}
    (hp : ∀ i, (P i).Pole t)
    (ho : ∀ z ∈ overlap t, (∀ i, (P i).ν ((P i).loc z) ≤ 1) → z ∈ other t)
    {d : ℤ} (h : Euler ((read P).domRestrict (affine t)) d)

include hp ho h

theorem index_genus {i : I} (r : Rational (P i)) :
    FiniteDimensional k (Space P ⧸ (affine t).map (read P)) ∧
    (finrank k (Space P ⧸ (affine t).map (read P)) : ℤ) = d+1 := by
  obtain ⟨_,hk⟩ := principal_kernel (r.point (hp i)) (read P) (by
    intro z hz
    rw [read_zero]
    exact ⟨ho z (affine_le t hz),fun h i => (hp i).regular h⟩)
  have he := h.difference
  have hf := h.coker
  rw [hk] at he
  unfold Triangular.Q at he hf
  rw [LinearMap.range_domRestrict] at he hf
  rw [Nat.cast_one] at he
  exact ⟨hf,sub_eq_iff_eq_add.mp he⟩

theorem index_witness (ht : Separating t) {g n : ℕ} (hn : 0 < n)
    (j : Fin n ↪ I) (r : ∀ a, Rational (P (j a))) (hg : d+1 = g) :
    Witness t g n := by
  obtain ⟨hf,he⟩ := index_genus hp ho h (r ⟨0,hn⟩)
  exact witness hp ho hf ht.transc ht.finite ht.sep hn j r (Int.ofNat_inj.mp (he.trans hg))

end
end UnitDistance.Ihara.Curve.Place
