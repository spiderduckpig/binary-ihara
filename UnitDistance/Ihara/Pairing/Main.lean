module

public import UnitDistance.Ihara.Pairing.Residue
public import UnitDistance.Ihara.Pairing.Comparison

@[expose] public section

/-!
# The local index of paired tuple lattices

For bases mutually dual under the sum over slots, the two signed
deficits add to the dimension between the integral tuple lattice
and its trace dual. The ambient Galois trace bound controls that
dimension even if the local action on slots is not faithful.
-/

namespace UnitDistance.Ihara.Pairing
open _root_.Ihara _root_.Ihara.Ram _root_.Ihara.Index LaurentSeries HahnSeries
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {k E G T ι : Type} [Field k] [Field E]
    [Algebra k⸨X⸩ E] [FiniteDimensional k⸨X⸩ E] [IsGalois k⸨X⸩ E]
    [Group G] [MulAction G T] [Fintype T] [Fintype ι]
    (r : Gal(E/k⸨X⸩) →* G)
    (A B : (ι → k⸨X⸩) ≃ₗ[k⸨X⸩] Tuples.space r T)

omit [Fintype T] in
/-- A residue test against every integral multiple detects every polar coefficient. -/
theorem polar_regular {y : ι → k⸨X⸩} (hy : y ∈ polar (lattice r A))
    {x : ι → k⸨X⸩} (hx : x ∈ lattice r A) :
    0 ≤ (∑ i, x i * y i).order := by
  let s := ∑ i, x i * y i
  change 0 ≤ s.order
  by_contra! h
  let n : ℤ := -1 - s.order
  let c : k⸨X⸩ := single n 1
  have hc : 0 ≤ c.order := by
    rw [show c = single n 1 from rfl, order_single one_ne_zero]
    unfold n
    omega
  have hz := hy _ (smul_mem_lattice r A hx hc)
  have he : (∑ i, (c • x) i * y i) = c * s := by
    unfold s
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_assoc c (x i) (y i)
  rw [residue_apply, he, show c = single n 1 from rfl, coeff_single_mul, one_mul,
    show (-1 : ℤ) - n = s.order by unfold n; omega] at hz
  rw [coeff_order_eq_zero.mp hz, order_zero] at h
  exact lt_irrefl _ h

theorem lattice_le_polar
    (hp : ∀ x y, ∑ t, (A x).val t * (B y).val t =
      algebraMap k⸨X⸩ E (∑ i, x i * y i)) :
    lattice r B ≤ polar (lattice r A) := by
  intro y hy x hx
  have hs : 0 ≤ (∑ i, x i * y i).order := by
    rw [← regular_base (E := E), ← hp]
    exact OrderFn.AtLeast.sum _ fun t _ => (order k E).regular_mul (hx t) (hy t)
  exact coeff_eq_zero_of_lt_order (lt_of_lt_of_le (by decide : (-1 : ℤ) < 0) hs)

theorem polar_bound {D : ℚ} (hD : TraceBound k⸨X⸩ (order k E) D)
    (hp : ∀ x y, ∑ t, (A x).val t * (B y).val t =
      algebraMap k⸨X⸩ E (∑ i, x i * y i))
    (y : ι → k⸨X⸩) (hy : y ∈ polar (lattice r A)) (t : T) :
    (order k E).AtLeast (-D) ((B y).val t) := by
  apply Tuples.dual_bound r t (order_aut k E) hD (B y)
  intro u hu
  obtain ⟨x,rfl⟩ := A.surjective u
  rw [show (∑ t, (B y).val t * (A x).val t) = ∑ t, (A x).val t * (B y).val t from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _, hp, regular_base]
  exact polar_regular r A hy (x := x) hu

/-- The sum of the signed deficits is nonnegative and at most the
number of coordinates times the normalized different bound. -/
theorem paired {D : ℚ} (hD : TraceBound k⸨X⸩ (order k E) D)
    (hp : ∀ x y, ∑ t, (A x).val t * (B y).val t =
      algebraMap k⸨X⸩ E (∑ i, x i * y i)) :
    ∃ a b : ℤ, Rel (lattice r A) (standard k ι) a ∧
      Rel (lattice r B) (standard k ι) b ∧ 0 ≤ a+b ∧
      ((a+b : ℤ) : ℚ) ≤ (Fintype.card ι : ℚ) * D := by
  obtain ⟨n,hn⟩ := cut_le_lattice r A
  obtain ⟨m,hm⟩ := cut_le_lattice r B
  have hB := lattice_le_polar r A B hp
  have hA : lattice r A ≤ polar (lattice r B) := by
    intro x hx y hy
    rw [residue_comm]
    exact hB hy x hx
  have hA' := hA.trans (polar_anti hm)
  have hB' := hB.trans (polar_anti hn)
  rw [polar_cut] at hA' hB'
  obtain ⟨a,ha⟩ := index_between hn hA'
  obtain ⟨b,hb⟩ := index_between hm hB'
  have h : Rel (lattice r B) (polar (lattice r A)) (a+b) := by
    rw [add_comm, ← neg_neg a]
    exact hb.trans (polar_index ha hn).symm
  refine ⟨a,b,ha,hb,h.nonneg hB,?_⟩
  obtain ⟨j,hj,he⟩ := h.as_jump hB
  rw [he, Int.cast_natCast]
  exact bound_enlargement r B (trace_nonneg hD) hb hj (polar_bound r A B hD hp)

end
end UnitDistance.Ihara.Pairing
