module

public import Ihara.LocalCharacter
public import Ihara.OrbitSum

@[expose] public section

/-!
# The inertia recurrence for a binary tower

The index of the image of a stabilizer in the Galois group of the
constant field extension gives a branch degree. A quadratic step
doubles their sum, less the degrees where the stabilizer character
is nonzero on inertia.
-/

namespace Ihara.Cover
noncomputable section
set_option autoImplicit false
open Tuples Module
open scoped Classical

variable {O K Ω : Type} [CommRing O] [Field K] [Field Ω]
    [Algebra O K] [Algebra O Ω] [Algebra K Ω] [IsScalarTower O K Ω]
    [IsSepClosed Ω] [IsGalois K Ω]
    {I : Type} {P : I → Type} [∀ i, Group (P i)]

section
variable {p : ℕ} [Fact p.Prime] [CharP Ω p]
    {D : ∀ i, PlaceData p K Ω (P i)} (C : Cover (PlaceData.places O D) p)
    (H : Subgroup C.G) (i : I)
    {Q : Type} [Group Q] (α : P i →* Q)

abbrev Branches := Branch (C.localMap i) (C.G ⧸ H)

def residueCount : ℕ := Inertia.count (C.f i) α (C.G ⧸ H)

def residueDegree (q : C.G ⧸ H) : ℕ := ((C.localStab H i q).map α).index

theorem residueCount_le : C.residueCount H i α ≤ H.index :=
  Inertia.count_le _ _ _

theorem index_le_residueCount [Finite (P i)] :
    H.index ≤ Nat.card α.ker * C.residueCount H i α :=
  Inertia.card_le _ _ _

theorem unramified_count [Finite (P i)] (h : α.ker = ⊥) :
    C.residueCount H i α = H.index :=
  Inertia.trivial_count (C.f i) α (C.G ⧸ H) h

theorem residueDegree_sum (hα : Function.Surjective α) [ft : Fintype (C.Branches H i)] :
    ∑ j, C.residueDegree H i α (point (C.localMap i) (C.G ⧸ H) j) =
      C.residueCount H i α := by
  letI : Fintype (Branch ((C.f i).comp (D i).e) (C.G ⧸ H)) := ft
  exact Inertia.sum_index (C.f i) α (C.G ⧸ H) (D i).e (D i).onto hα

theorem residueDegree_field {k N : Type} [Field k] [Field N] [Algebra k N]
    [FiniteDimensional k N] [IsGalois k N] (a : P i →* Gal(N/k)) (q : C.G ⧸ H) :
    finrank k (IntermediateField.fixedField ((C.localStab H i q).map a)) =
      C.residueDegree H i a q := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index,
    IntermediateField.fixingSubgroup_fixedField]
  rfl

end

variable [CharP Ω 2]
    {D : ∀ i, PlaceData 2 K Ω (P i)} (C : Cover (PlaceData.places O D) 2)
    (H : Subgroup C.G) (χ : H →* Multiplicative (ZMod 2)) (i : I)
    {Q : Type} [Group Q] (α : P i →* Q)

theorem inertia_pairs (ho : Function.Surjective χ) :
    Inertia.Pairs (C.f i) α (D i).e (Cosets.project (next_le H χ))
      (fun j => C.ramifies H χ i α (point (C.localMap i) (C.G ⧸ H) j)) := by
  obtain ⟨a,ha⟩ := ho (Multiplicative.ofAdd 1)
  intro j
  let q := point (C.localMap i) (C.G ⧸ H) j
  let b : C.G ⧸ nextSubgroup H χ := QuotientGroup.mk (q.out * a.val)
  have hb : Cosets.project (next_le H χ) b = q :=
    (Cosets.project_right _ q.out a).trans (QuotientGroup.out_eq' q)
  have hp (y) (hy : Cosets.project (next_le H χ) y = q) :
      y = C.liftPoint H χ q ∨ y = b :=
    Cosets.two χ a ha q.out y (hy.trans (QuotientGroup.out_eq' q).symm)
  refine ⟨C.liftPoint H χ q,b,C.project_liftPoint H χ q,hb,hp,?_⟩
  rw [Inertia.orbit_eq]
  constructor
  · rintro ⟨u,hu,hχ⟩
    refine ⟨u.val,hu,(hp _ ?_).resolve_left (mt (C.fixes_liftPoint H χ i q u).mp hχ)⟩
    rw [Cosets.project_smul,C.project_liftPoint]
    exact u.property
  · rintro ⟨u,hu,he⟩
    have hm : u ∈ C.localStab H i q := by
      rw [C.localStab_iff,← C.project_liftPoint H χ q,← Cosets.project_smul,he,hb,C.project_liftPoint]
    refine ⟨⟨u,hm⟩,hu,fun h => Cosets.distinct χ a ha q.out ?_⟩
    exact ((C.fixes_liftPoint H χ i q ⟨u,hm⟩).mpr h).symm.trans he

theorem residueCount_step (ho : Function.Surjective χ) (hα : Function.Surjective α)
    [ft : Fintype (C.Branches H i)] :
    C.residueCount (nextSubgroup H χ) i α +
      (∑ j, if C.ramifies H χ i α (point (C.localMap i) (C.G ⧸ H) j)
        then C.residueDegree H i α (point (C.localMap i) (C.G ⧸ H) j) else 0)
      = 2 * C.residueCount H i α := by
  letI : Fintype (Branch ((C.f i).comp (D i).e) (C.G ⧸ H)) := ft
  exact Inertia.double_count (C.f i) α (D i).e (D i).onto hα
    (Cosets.project (next_le H χ)) (Cosets.project_smul _)
    (fun j => C.ramifies H χ i α (point (C.localMap i) (C.G ⧸ H) j))
    (C.inertia_pairs H χ i α ho)

end
end Ihara.Cover
