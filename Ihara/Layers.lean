module

public import Ihara.Relative
public import Ihara.Fields
public import Ihara.PrimeIndex

@[expose] public section

/-!
# The global layers of a prescribed cover

Index the intermediate fields by subgroups of the finite quotient. Each
prime-index step has a primitive integral on the affine chart, transforming
by the chosen scalar character. This description is simultaneous at all
places, including places with nontrivial decomposition and inertia groups.
-/

namespace Ihara
noncomputable section
set_option autoImplicit false
open Module asClosure

namespace Cover

variable {p : ℕ} {O K Ω : Type} [CommRing O] [Field K] [Field Ω]
    [Algebra O K] [Algebra O Ω] [Algebra K Ω] [IsScalarTower O K Ω]
    [Fact p.Prime] [CharP Ω p] [IsSepClosed Ω] [IsGalois K Ω]
    {I : Type} {P : I → Type} [∀ i, Group (P i)]
    {A : Places (GroupOfCover p O K Ω) P} (C : Cover A p)

def actionMap : Gal(Ω/K) →* C.G := C.ρ.comp (absolute p O K Ω).quotient

theorem action_surj : Function.Surjective C.actionMap :=
  C.onto.comp (absolute p O K Ω).quotient_onto

theorem action_lc : IsLocallyConstant C.actionMap :=
  C.lc.comp_continuous (absolute p O K Ω).quotient_continuous

variable (H : Subgroup C.G)

theorem fixed_iff (z : Ω) :
    z ∈ subfield C H ↔ ∀ σ : Gal(Ω/K), C.actionMap σ ∈ H → σ z = z :=
  IntermediateField.mem_fixedField_iff _ _

theorem first_field : subfield C ⊤ = ⊥ := by
  rw [subfield,Subgroup.comap_top,InfiniteGalois.fixedField_bot]

theorem subfield_factors : (subfield C H).fixingSubgroup = H.comap C.actionMap := by
  have ho : IsOpen (H.comap C.actionMap : Set Gal(Ω/K)) := C.action_lc H
  let N : ClosedSubgroup Gal(Ω/K) :=
    ⟨H.comap C.actionMap,(H.comap C.actionMap).isClosed_of_isOpen ho⟩
  exact InfiniteGalois.fixingSubgroup_fixedField N

theorem finite_layer : FiniteDimensional K (subfield C H) := by
  apply (InfiniteGalois.isOpen_iff_finite _).mp
  rw [subfield_factors]
  exact C.action_lc H

theorem layer_degree : finrank K (subfield C H) = H.index := by
  have := C.finite_layer H
  rw [IntermediateField.finrank_eq_fixingSubgroup_index,C.subfield_factors]
  exact H.index_comap_of_surjective C.action_surj

variable (χ : H →* Multiplicative (ZMod p))

theorem layer_le : subfield C H ≤ subfield C (nextSubgroup H χ) := by
  intro z hz
  exact (C.fixed_iff _ z).mpr fun σ hσ => (C.fixed_iff _ z).mp hz σ (next_le H χ hσ)

theorem step_degree (hi : χ.ker.index = p) :
    finrank K (subfield C (nextSubgroup H χ)) = p * finrank K (subfield C H) := by
  rw [C.layer_degree,C.layer_degree,next_index H χ hi]

/-- A witness for the whole step, including its transformation law. -/
structure Primitive (z : Ω) : Prop where
  integral : IsIntegral O z
  action : ∀ (σ : Gal(Ω/K)) (hσ : C.actionMap σ ∈ H),
    σ z - z = ZMod.castHom (m := p) dvd_rfl Ω (χ ⟨C.actionMap σ,hσ⟩).toAdd

theorem primitive : ∃ z : Ω, C.Primitive H χ z := by
  obtain ⟨z,hi,he⟩ := relative_primitive C.ρ H C.lc χ
  exact ⟨z,hi,he⟩

variable {C H χ} {z : Ω}

namespace Primitive

theorem mem (hz : C.Primitive H χ z) : z ∈ subfield C (nextSubgroup H χ) := by
  apply (C.fixed_iff _ _).mpr
  intro σ hσ
  have hm := next_le H χ hσ
  have he := hz.action σ hm
  rw [(next_mem H χ _ hm).mp hσ] at he
  exact sub_eq_zero.mp (he.trans (map_zero _))

theorem difference (hz : C.Primitive H χ z) : z^p - z ∈ subfield C H := by
  apply (C.fixed_iff _ _).mpr
  intro σ hσ
  have h : (σ z - z)^p = σ z - z := by
    rw [hz.action σ hσ,← map_pow,ZMod.pow_card]
  rw [sub_pow_char] at h
  rw [map_sub,map_pow]
  exact sub_eq_sub_iff_sub_eq_sub.mpr h

theorem difference_integral (hz : C.Primitive H χ z) : IsIntegral O (z^p-z) :=
  (hz.integral.pow p).sub hz.integral

theorem translate (hz : C.Primitive H χ z) (ho : Function.Surjective χ) :
    ∃ σ : Gal(Ω/K), C.actionMap σ ∈ H ∧ σ z - z = 1 := by
  obtain ⟨g,hg⟩ := ho (Multiplicative.ofAdd 1)
  obtain ⟨σ,hσ⟩ := C.action_surj g.val
  have hm : C.actionMap σ ∈ H := hσ.symm ▸ g.property
  refine ⟨σ,hm,?_⟩
  have he : (⟨C.actionMap σ,hm⟩ : H) = g := Subtype.ext hσ
  rw [hz.action σ hm,he,hg]
  exact map_one _

theorem not_mem (hz : C.Primitive H χ z) (ho : Function.Surjective χ) :
    z ∉ subfield C H := by
  obtain ⟨σ,hm,he⟩ := hz.translate ho
  intro h
  rw [(C.fixed_iff H z).mp h σ hm,sub_self] at he
  exact zero_ne_one he

end Primitive

/-- Induction from the base to the full cover along prime-degree layers. -/
theorem induction (C : Cover A p) (Q : Subgroup C.G → Prop) (base : Q ⊤)
    (step : ∀ (H : Subgroup C.G) (χ : H →* Multiplicative (ZMod p)),
      Function.Surjective χ → χ.ker.index = p → ∀ z : Ω, C.Primitive H χ z →
      Q H → Q (nextSubgroup H χ)) : Q ⊥ := by
  obtain ⟨n,hn⟩ := C.isP.exists_card_eq
  have aux (m : ℕ) (H : Subgroup C.G) (he : Nat.card H = p ^ m) (hQ : Q H) : Q ⊥ := by
    induction m generalizing H with
    | zero =>
      have hb : H = ⊥ := H.eq_bot_of_card_eq (he.trans (pow_zero p))
      rwa [hb] at hQ
    | succ m ih =>
      obtain ⟨χ,hχ,hi,hc⟩ := prime_character he
      obtain ⟨z,hz⟩ := C.primitive H χ
      exact ih _ ((next_card H χ).trans hc) (step H χ hχ hi z hz hQ)
  exact aux n ⊤ (by rw [Subgroup.card_top,hn]) base

end Cover
end
end Ihara
