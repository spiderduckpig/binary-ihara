module

public import Ihara.IndexChange
public import Ihara.TupleTrace
public import Ihara.OrderIntegral

@[expose] public section

/-!
# Laurent coefficient lattices and local tuples

The standard lattice records integral coefficients in base coordinates.
The lattice of a change of coordinates tests integrality after evaluation
at all slots of an equivariant tuple.
-/

namespace UnitDistance.Ihara.Pairing
open _root_.Ihara _root_.Ihara.Ram _root_.Ihara.Index LaurentSeries HahnSeries
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

section
variable (k ι : Type) [Field k]

/-- Series vectors with every coefficient below exponent `n` zero. -/
def cut (n : ℤ) : Submodule k (ι → k⸨X⸩) where
  carrier := {z | ∀ i j, j < n → (z i).coeff j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hx hy i j hj := by rw [Pi.add_apply, coeff_add, hx i j hj, hy i j hj, zero_add]
  smul_mem' c _ hx i j hj := by rw [Pi.smul_apply, coeff_smul, hx i j hj, smul_zero]

def standard := cut k ι 0

variable {k ι}

theorem mem_cut (z : ι → k⸨X⸩) (n : ℤ) :
    z ∈ cut k ι n ↔ ∀ i, z i = 0 ∨ n ≤ (z i).order := by
  constructor
  · intro h i
    exact or_iff_not_imp_right.mpr fun hn =>
      coeff_order_eq_zero.mp (h i _ (lt_of_not_ge hn))
  · intro h i j hj
    rcases h i with he|hl
    · rw [he]; rfl
    exact coeff_eq_zero_of_lt_order (hj.trans_le hl)

theorem mem_standard (z : ι → k⸨X⸩) :
    z ∈ standard k ι ↔ ∀ i, 0 ≤ (z i).order := by
  rw [standard, mem_cut]
  exact forall_congr' fun _ => or_iff_right_of_imp (fun h => by rw [h, order_zero])

theorem mem_standard_val (z : ι → k⸨X⸩) :
    z ∈ standard k ι ↔ ∀ i, Valued.v (z i) ≤ 1 := by
  simp only [mem_standard, order_nonneg_iff]

theorem smul_constants (c : k) (z : ι → k⸨X⸩) :
    c • z = (single 0 c : k⸨X⸩) • z := by
  funext i
  exact (single_zero_mul_eq_smul (r := c) (x := z i)).symm

theorem cut_anti {a b : ℤ} (h : a ≤ b) : cut k ι b ≤ cut k ι a :=
  fun _ hx i j hj => hx i j (hj.trans_le h)

end

section
variable {k E G T ι : Type} [Field k] [Field E]
    [Algebra k⸨X⸩ E] [FiniteDimensional k⸨X⸩ E] [IsGalois k⸨X⸩ E]
    [Group G] [MulAction G T]
    (r : Gal(E/k⸨X⸩) →* G)
    (A : (ι → k⸨X⸩) ≃ₗ[k⸨X⸩] Tuples.space r T)

omit [FiniteDimensional k⸨X⸩ E] [IsGalois k⸨X⸩ E] in
theorem slot_smul (c : k⸨X⸩) (z : ι → k⸨X⸩) (t : T) :
    (A (c • z)).val t = algebraMap k⸨X⸩ E c * (A z).val t := by
  rw [map_smul]
  exact Algebra.smul_def c ((A z).val t)

theorem regular_base (c : k⸨X⸩) :
    (order k E).AtLeast 0 (algebraMap k⸨X⸩ E c) ↔ 0 ≤ c.order := by
  rw [OrderFn.atLeast_zero, order_base]
  exact_mod_cast Iff.rfl

/-- The preimage of the integral tuples in the coordinates `A`. -/
def lattice : Submodule k (ι → k⸨X⸩) where
  carrier := {z | ∀ t, (order k E).AtLeast 0 ((A z).val t)}
  zero_mem' t := by rw [map_zero]; exact (order k E).zero_bound 0
  add_mem' hx hy t := by rw [map_add]; exact (hx t).add (hy t)
  smul_mem' c z hz t := by
    rw [smul_constants c z, slot_smul]
    apply (order k E).regular_mul _ (hz t)
    rw [regular_base]
    change 0 ≤ (single (0 : ℤ) c).order
    by_cases hc : c = 0
    · simp [hc]
    rw [order_single hc]

theorem mem_lattice (z : ι → k⸨X⸩) :
    z ∈ lattice r A ↔ ∀ t, (order k E).AtLeast 0 ((A z).val t) := Iff.rfl

theorem smul_mem_lattice {z : ι → k⸨X⸩} (hz : z ∈ lattice r A)
    {c : k⸨X⸩} (hc : 0 ≤ c.order) : c • z ∈ lattice r A := by
  intro t
  rw [slot_smul]
  exact (order k E).regular_mul ((regular_base c).mpr hc) (hz t)

end

end
end UnitDistance.Ihara.Pairing
