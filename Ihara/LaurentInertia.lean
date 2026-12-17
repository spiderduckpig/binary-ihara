module

public import Ihara.LocalResidue
public import Ihara.Displacement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.FieldTheory.Perfect

@[expose] public section

/-!
# Invariant digits for a local p-extension

For a given residue take its inverse Frobenius iterate with exponent
the order of inertia. Lift that element and multiply all its inertia
translates. This gives an invariant lift of the original residue.
-/

namespace Ihara.Ram
noncomputable section
set_option autoImplicit false
open Module LaurentSeries PowerSeries IsLocalRing OrderFn
open scoped Classical

variable (k L : Type) [Field k] [Field L] [Algebra k⸨X⸩ L] [FiniteDimensional k⸨X⸩ L]
    [IsGalois k⸨X⸩ L]

def uniformizer : L := (least_order k L).choose
def step : ℚ := (order k L).v (uniformizer k L)

theorem step_pos : 0 < step k L := (least_order k L).choose_spec.1

theorem step_iff (x : L) : (order k L).AtLeast (step k L) x ↔
    x = 0 ∨ 0 < (order k L).v x :=
  ⟨fun h => h.imp_right (lt_of_lt_of_le (step_pos k L)),
   fun h => h.imp_right ((least_order k L).choose_spec.2 x)⟩

theorem aut_bound (g : Gal(L/k⸨X⸩)) {x : L} {r : ℚ} (h : (order k L).AtLeast r x) :
    (order k L).AtLeast r (g x) := by
  rcases h with rfl|h
  · exact Or.inl (map_zero _)
  · exact Or.inr (by rw [order_aut]; exact h)

def inertia : Subgroup Gal(L/k⸨X⸩) where
  carrier := {g | ∀ x : L, (order k L).AtLeast 0 x →
    (order k L).AtLeast (step k L) (g x-x)}
  one_mem' := fun x _ => Or.inl (sub_self x)
  mul_mem' := by
    intro g h hg hh x hx
    exact (hg (h x) (aut_bound k L h hx)).trans (hh x hx)
  inv_mem' := by
    intro g hg x hx
    have h := hg (g⁻¹ x) (aut_bound k L g⁻¹ hx)
    rw [show g (g⁻¹ x) = x from g.apply_symm_apply x] at h
    exact h.swap

def restrictInertia : inertia k L →* RingAut L where
  toFun g := g.val.toRingEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

theorem fixed_residue (g : inertia k L) (x : L) (hx : (order k L).AtLeast 0 x) :
    (order k L).AtLeast (step k L) (g.val x-x) := g.property x hx

section
variable [Algebra k⟦X⟧ L] [IsScalarTower k⟦X⟧ k⸨X⸩ L]

attribute [local instance] whole_local

theorem residue_iff (x y : Whole k L) :
    residue (Whole k L) x = residue (Whole k L) y ↔
      (order k L).AtLeast (step k L) (x.val-y.val) := by
  rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff,mem_maximalIdeal,mem_nonunits_iff,
    whole_nonunit k L,step_iff]
  rfl

variable (p : ℕ) [Fact p.Prime] [CharP k p] [Finite k]

theorem invariant_lift (hG : IsPGroup p Gal(L/k⸨X⸩)) (x : L) (hx : (order k L).AtLeast 0 x) :
    ∃ a : L, (order k L).AtLeast 0 a ∧ (∀ g : inertia k L, g.val a = a) ∧
      (order k L).AtLeast (step k L) (x-a) := by
  let O := Whole k L
  let _ : Finite (ResidueField O) := whole_residue_finite k L
  let _ : CharP (ResidueField O) p := CharP.of_ringHom_of_ne_zero
    ((residue O).comp ((algebraMap k⟦X⟧ O).comp (C (R := k)))) p (Fact.out : p.Prime).ne_zero
  let z : O := ⟨x,integral_of_order k L hx⟩
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp (hG.to_subgroup (inertia k L))
  rw [Nat.card_eq_fintype_card] at hn
  obtain ⟨b,hb⟩ := (bijective_iterateFrobenius (ResidueField O) p n).surjective (residue O z)
  obtain ⟨y,hy⟩ := residue_surjective b
  let u : inertia k L → O := fun g => ⟨g.val y.val,integral_of_order k L
    (aut_bound k L g.val (Or.inr (whole_order k L y)))⟩
  have hu (g : inertia k L) : residue O (u g) = b :=
    ((residue_iff k L (u g) y).mpr
      (fixed_residue k L g y.val (Or.inr (whole_order k L y)))).trans hy
  let a : O := ∏ g, u g
  refine ⟨a.val,Or.inr (whole_order k L a),?_,(residue_iff k L z a).mp ?_⟩
  · intro h
    have ha : a.val = ∏ g : inertia k L, g.val y.val :=
      map_prod (integralClosure k⟦X⟧ L).val u _
    rw [ha,map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft h) _ _ fun g => rfl
  · change residue O z = residue O (∏ g, u g)
    simp only [map_prod,hu,Finset.prod_const,Finset.card_univ,hn]
    exact hb.symm

end

variable (p : ℕ) [Fact p.Prime] [CharP k p] [Finite k]

def inertial (hG : IsPGroup p Gal(L/k⸨X⸩)) : Inertial L (inertia k L) (order k L) where
  σ := restrictInertia k L
  inj := fun _ _ h => Subtype.ext (AlgEquiv.ext fun x => DFunLike.congr_fun h x)
  iso g x := order_aut k L g.val x
  π := uniformizer k L
  pos := step_pos k L
  digit := by
    let _ : Algebra k⟦X⟧ L := ((algebraMap k⸨X⸩ L).comp (algebraMap k⟦X⟧ k⸨X⸩)).toAlgebra
    let _ : IsScalarTower k⟦X⟧ k⸨X⸩ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    intro x hx
    obtain ⟨a,ha,hg,he⟩ := invariant_lift k L p hG x hx
    have hπ : uniformizer k L ≠ 0 := fun h => by
      have hh := step_pos k L
      rw [step,h,OrderFn.zero] at hh
      exact lt_irrefl _ hh
    refine ⟨a,(x-a)/uniformizer k L,ha,?_,hg,?_⟩
    · simpa only [step,sub_self] using he.div hπ
    · rw [mul_div_cancel₀ _ hπ,add_sub_cancel]

end
end Ihara.Ram
