module

public import UnitDistance.Ihara.InertiaKernel

@[expose] public section

/-!
# Quadratic pole order for every subgroup

The local scalar equation can be represented by a constant or a simple
pole in the current fixed field. The value of the starting parameter z
is measured in the full field. There is no surjectivity hypothesis on
the projection of the subgroup to the original Frobenius group.
-/
namespace UnitDistance.Ihara.Local.Trace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {H B E Γ : Type} [Group H] [Group B] [Fintype B] [Field E] {q : H →* B}

theorem two_cosets (V : AddSubgroup E) [Finite V] {a : E} (ha : a ∉ V)
    {I : Type} (u : I → E) (hi : Function.Injective u)
    (h : ∀ x, x ∈ Set.range u ↔ x ∈ V ∨ x-a ∈ V) :
    Nat.card I = 2 * Nat.card V := by
  let w : V ⊕ V → E := Sum.elim (fun x => (x:E)) (fun x => (x:E)+a)
  have hneq (x y : V) : (x:E) ≠ (y:E) + a := by
    intro he
    have hv := V.sub_mem x.property y.property
    rw [he,add_sub_cancel_left] at hv
    exact ha hv
  have hw : Function.Injective w := by
    rintro (x|x) (y|y) he
    · exact congrArg Sum.inl (Subtype.ext he)
    · exact (hneq _ _ he).elim
    · exact (hneq _ _ he.symm).elim
    · exact congrArg Sum.inr (Subtype.ext (add_right_cancel he))
  have he : Set.range u = Set.range w := by
    ext x
    rw [h]
    constructor
    · rintro (hx|hx)
      · exact ⟨.inl ⟨x,hx⟩,rfl⟩
      · exact ⟨.inr ⟨x-a,hx⟩,sub_add_cancel _ _⟩
    · rintro ⟨y,rfl⟩
      cases y with
      | inl y => exact Or.inl y.property
      | inr y =>
        right
        change (y:E) + a - a ∈ V
        rw [add_sub_cancel_right]
        exact y.property
  rw [← Set.ncard_range_of_injective hi,he,Set.ncard_range_of_injective hw,Nat.card_sum,two_mul]

variable (T : Trace E q) (z : E) (hz : ∀ g, T.shift z g ∈ T.constants) (χ : Character H E)
variable [Finite H]

theorem kernel_finite : Finite (T.translationKernel z hz χ) := by
  apply Set.finite_coe_iff.mpr
  apply (Set.finite_range (T.shift z)).subset
  rintro x ⟨g,_,_,he⟩
  exact ⟨g,he⟩

theorem kernel_card (hi : ∀ g h, q g = 1 → q h = 1 → T.shift z g = T.shift z h → g = h)
    {a : H} (ha : q a = 1) (ha' : χ.val a = 1) :
    Nat.card q.ker = 2 * Nat.card (T.translationKernel z hz χ) := by
  letI := T.kernel_finite z hz χ
  have r := T.inertia_of_character z hz χ hi ha ha'
  let u : q.ker → E := fun x => T.shift z x
  have hu : Function.Injective u :=
    fun x y hxy => Subtype.ext (hi x y x.property y.property hxy)
  apply two_cosets _ r.nonzero u hu
  intro x
  constructor
  · rintro ⟨g,rfl⟩
    exact (r.restriction g g.property).imp And.right And.right
  · rintro (⟨g,hg,_,he⟩|⟨g,hg,_,he⟩)
    · exact ⟨⟨g,hg⟩,he⟩
    · refine ⟨⟨g*a,by change q (g*a) = 1; simp [hg,ha]⟩,?_⟩
      change T.shift z (g*a) = x
      rw [T.shift_mul_ker z hz hg,he,sub_add_cancel]

variable [LinearOrderedCommGroupWithZero Γ] [CharP E 2]
include hz

/-- If the character is nontrivial on translations its Artin–Schreier right
side has precisely one pole in the normalization of the current fixed field. -/
theorem ramified (hi : ∀ g h, q g = 1 → q h = 1 → T.shift z g = T.shift z h → g = h)
    (ν : Valuation E Γ) (hν : ∀ c ∈ T.constants, c ≠ 0 → ν c = 1)
    (hp : 1 < ν z) {a : H} (ha : q a = 1) (ha' : χ.val a = 1) :
    ∃ y : E, (∀ g, T.act g y = y + χ.val g) ∧
      (∀ g, T.act g (y^2+y) = y^2+y) ∧ 1 < ν y ∧
      ν (y^2+y) = (ν z)^(Nat.card q.ker) := by
  letI := T.kernel_finite z hz χ
  letI := Fintype.ofFinite (T.translationKernel z hz χ)
  have r := T.inertia_of_character z hz χ hi ha ha'
  obtain ⟨y,hy,he⟩ := r.pole ν hν hp (χ.cocycle T) (χ.constant T)
  have hy' : 1 < ν y := (one_lt_pow₀ hp Fintype.card_pos.ne').trans_eq he.symm
  refine ⟨y,hy,invariant_as hy χ.bit,hy',?_⟩
  rw [pole_AS ν hy',he,T.kernel_card z hz χ hi ha ha',Nat.card_eq_fintype_card,
    ← pow_mul,mul_comm]

theorem dichotomy (hi : ∀ g h, q g = 1 → q h = 1 → T.shift z g = T.shift z h → g = h)
    (ν : Valuation E Γ) (hν : ∀ c ∈ T.constants, c ≠ 0 → ν c = 1) (hp : 1 < ν z) :
    ∃ y : E, (∀ g, T.act g y = y + χ.val g) ∧
      (∀ g, T.act g (y^2+y) = y^2+y) ∧
      ((y ∈ T.constants ∧ ∀ g, q g = 1 → χ.val g = 0) ∨
      (1 < ν y ∧ ν (y^2+y) = (ν z)^(Nat.card q.ker))) := by
  by_cases h : ∀ g, q g = 1 → χ.val g = 0
  · obtain ⟨y,hc,hy⟩ := T.unramified χ.val (χ.cocycle T) (χ.constant T) h
    exact ⟨y,hy,invariant_as hy χ.bit,Or.inl ⟨hc,h⟩⟩
  · push Not at h
    obtain ⟨a,ha,ha'⟩ := h
    obtain ⟨y,hy,hf,hr⟩ := T.ramified z hz χ hi ν hν hp ha ((χ.bit a).resolve_left ha')
    exact ⟨y,hy,hf,Or.inr hr⟩

end
end UnitDistance.Ihara.Local.Trace
